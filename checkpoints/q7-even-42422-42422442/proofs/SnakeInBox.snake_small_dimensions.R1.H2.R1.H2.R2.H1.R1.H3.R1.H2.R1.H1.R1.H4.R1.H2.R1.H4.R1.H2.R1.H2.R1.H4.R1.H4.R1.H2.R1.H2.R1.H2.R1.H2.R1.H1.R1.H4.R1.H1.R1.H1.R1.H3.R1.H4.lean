import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s25546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144026463994478659) (lf 57349) (lf 57349)) (node (lf 134702859460757) (lf 1135019269169315916) (lf 134702859460757) (lf 134702859460757)) (node (lf 9224371956932425629850) (lf 1130538762775740532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 5167751181) (lf 131954281414768) (lf 5167751181) (lf 5167751181)) (node (lf 1466523) (lf 138004279394312) (lf 1466523) (lf 1466523)) (node (lf 16443547813) (lf 1107967979624726550) (lf 16443547813) (lf 16443547813)) (lf 3211559)) (node (node (lf 101715094462613) (lf 112163072180300) (lf 101715094462613) (lf 101715094462613)) (node (lf 1035945575462789254) (lf 1044920335768289302) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9298240007368016167116) (lf 140753863868464) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162467)) (node (node (lf 24741897609229) (lf 1008906383766503470) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731860) (lf 138005219033136) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 7852433461) (lf 139648916717694))) (node (node (node (lf 1335431) (lf 1144046255204073539) (lf 1335431) (lf 1335431)) (node (lf 93694038668630720082395158) (lf 1144024264971288648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321431) (lf 118753162035208) (lf 15101321431) (lf 15101321431)) (lf 141304358904033)) (node (node (lf 96216999387275) (lf 138548129792084) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058221) (lf 747682759690207244) (lf 12685058221) (lf 12685058221)) (node (lf 15638257831) (lf 1098968476816900132) (lf 15638257831) (lf 15638257831)) (lf 3309873)) (node (node (lf 1351843) (lf 1080976070956417100) (lf 1351843) (lf 1351843)) (node (lf 128107668906183) (lf 1044925283906158628) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175194347) (lf 8560262136579375169606) (lf 16175194347) (lf 16175194347)) (lf 3252619)) (node (node (lf 26941189349415) (lf 1008906384169156660) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415303) (lf 1130533262130511942) (lf 135804250415303) (lf 135804250415303)) (lf 69826975031351) (lf 810743601377476654))) (node (node (node (lf 1105927) (lf 810742500590780460) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 138553498501204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827459) (lf 738667310071709708) (lf 827459) (lf 827459)) (lf 3416479)) (node (node (lf 14161191059) (lf 963864888458526764) (lf 14161191059) (lf 14161191059)) (node (lf 17114325167) (lf 698140415144149006) (lf 17114325167) (lf 17114325167)) (node (lf 1080992019110461640) (lf 9076843009546522525732) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)) (node (node (lf 125905692565637) (lf 1144046256949018736) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480331) (lf 91269867634726) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946257) (lf 1108015258624950352) (lf 62129856946257) (lf 62129856946257)) (lf 3441023)) (node (node (lf 131403384938639) (lf 1080962874132299828) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401673) (lf 138005084799056) (lf 5973401673) (lf 5973401673)) (lf 7986815033) (lf 1135006070465912884))) (node (node (node (lf 13356032135) (lf 98965710864436) (lf 13356032135) (lf 13356032135)) (node (lf 12416622745) (lf 137998775795720) (lf 12416622745) (lf 12416622745)) (node (lf 1089999768121016482) (lf 738671705970737172) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3277079)) (node (node (lf 3691175955) (lf 105565197107252) (lf 3691175955) (lf 3691175955)) (node (lf 15302492360) (lf 891797948303196180) (lf 15302492360) (lf 15302492360)) (node (lf 110016824881924623630630956) (lf 1062958370958917680) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375445)) (node (node (lf 12349391012) (lf 1135012670757371948) (lf 12349391012) (lf 12349391012)) (node (lf 130856783495310) (lf 101163324604464) (lf 130856783495310) (lf 130856783495310)) (node (lf 1153054011731837160) (lf 9076897092324469669996) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 95668451606574)) (node (node (lf 12282388627) (lf 1008918478931460150) (lf 12282388627) (lf 12282388627)) (node (lf 1007699) (lf 1130538761970434152) (lf 1007699) (lf 1007699)) (lf 2056427) (lf 117660629778499)))) (node (node (node (node (lf 548869) (lf 138549404860500) (lf 548869) (lf 548869)) (node (lf 9002857885867424759956) (lf 123159665180758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761941) (lf 1044912086343319560) (lf 761941) (lf 761941)) (lf 115457101795695841518534718)) (node (node (lf 95117487743109) (lf 123158725263432) (lf 95117487743109) (lf 95117487743109)) (node (lf 2056347) (lf 138004682096648) (lf 2056347) (lf 2056347)) (node (lf 7986815079) (lf 1153052356557783062) (lf 7986815079) (lf 7986815079)) (lf 3326247)) (node (node (lf 118757524684948) (lf 131954281480304) (lf 118757524684948) (lf 118757524684948)) (node (lf 44535120453641) (lf 1130534358420930582) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298226494919463764140) (lf 1107986671322398776) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211625)) (node (node (lf 59926403915789) (lf 123158188638254) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308438262711230484) (lf 101165472284728) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 138554908754148) (lf 810742495423397932))) (node (node (node (lf 1089541) (lf 98966248226868) (lf 1089541) (lf 1089541)) (node (lf 93696104730989123407757334) (lf 1080987069293920328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114587351) (lf 135247849717768) (lf 17114587351) (lf 17114587351)) (lf 141304224686273)) (node (node (lf 11745239183) (lf 1144031962760986710) (lf 11745239183) (lf 11745239183)) (node (lf 1564735) (lf 1130512367516958732) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 891802891542118436) (lf 16577781959) (lf 16577781959)) (lf 3506485)) (node (node (lf 1351717) (lf 15033630804) (lf 1351717) (lf 1351717)) (node (lf 5167996939) (lf 1071946881670430756) (lf 5167996939) (lf 5167996939)) (node (lf 140203907735727) (lf 1153049061244076102) (lf 140203907735727) (lf 140203907735727)) (lf 3187075)) (node (node (lf 61026184060943) (lf 1080969475765698612) (lf 61026184060943) (lf 61026184060943)) (node (lf 118211661586583) (lf 1107994370387132486) (lf 118211661586583) (lf 118211661586583)) (lf 140204310323415) (lf 900815593925050414))) (node (node (node (lf 4764803079) (lf 918828891647868972) (lf 4764803079) (lf 4764803079)) (node (lf 9076653868811560468630) (lf 1144037465016746070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876579) (lf 972854491231944716) (lf 876579) (lf 876579)) (lf 3547567)) (node (node (lf 1220629) (lf 1144008873553674284) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 891797947900542990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726059) (lf 1044926379995037734) (lf 15906726059) (lf 15906726059)) (lf 3293511)) (node (node (lf 10847144907794593103878) (lf 1008901985585709100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480269) (lf 1044926383417786406) (lf 15906480269) (lf 15906480269)) (node (lf 62129856716849) (lf 8707908156658962727000) (lf 62129856716849) (lf 62129856716849)) (lf 94568939913260)) (node (node (lf 1071961176664260750) (lf 1135030263480287284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709622509721) (lf 1062968269717995608) (lf 123709622509721) (lf 123709622509721)) (lf 7852466233) (lf 123157517459510))) (node (node (node (lf 1188989884648439812) (lf 105565331259446) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 417835) (lf 137999849668616) (lf 417835) (lf 417835)) (node (lf 7047258149) (lf 1062930883168305172) (lf 7047258149) (lf 7047258149)) (lf 3473693)) (node (node (lf 10256777044238822162438) (lf 1080962876816883764) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15302492292) (lf 1130531059751780372) (lf 15302492292) (lf 15302492292)) (node (lf 132507057873069) (lf 130849266335792) (lf 132507057873069) (lf 132507057873069)) (lf 3539285)) (node (node (lf 15570763942) (lf 9298059827641410191404) (lf 15570763942) (lf 15570763942)) (node (lf 184725470322764) (lf 16844980272) (lf 184725470322764) (lf 184725470322764)) (node (lf 140753663525096) (lf 1153056760509939822) (lf 140753663525096) (lf 140753663525096)) (lf 12886147107)) (node (node (lf 31339638579237) (lf 1080987068085960758) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810635) (lf 1130534364192292972) (lf 1810635) (lf 1810635)) (lf 14020088513050675216444) (lf 138551351337084)))) (node (node (node (node (lf 548883) (lf 1135024762163740739) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 138553499058300) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 17180262408) (lf 15101305037) (lf 15101305037)) (lf 9445881521099734106334)) (node (node (lf 774698310208405636) (lf 112159850397772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 499765) (lf 138005219033096) (lf 499765) (lf 499765)) (node (lf 7449927751) (lf 747687703466000420) (lf 7449927751) (lf 7449927751)) (lf 3506477)) (node (node (lf 1269907) (lf 109961364013128) (lf 1269907) (lf 1269907)) (node (lf 57730333810761) (lf 90170355744804) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574767) (lf 9076897063737167347768) (lf 69826572574767) (lf 69826572574767)) (lf 3244397)) (node (node (lf 90673421238057828838834188) (lf 9298059828740921819182) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65426780905495) (lf 1130537659237564472) (lf 65426780905495) (lf 65426780905495)) (lf 1135041812513980596) (lf 900814488306475052))) (node (node (node (lf 2483134469) (lf 112160387760204) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669479) (lf 9372026963314640552008) (lf 135802102669479) (lf 135802102669479)) (node (lf 1153045214564942040) (lf 1062977062656868360) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1157564759124345024)) (node (node (lf 9731948684) (lf 1135039057157390448) (lf 9731948684) (lf 9731948684)) (node (lf 516143) (lf 1130531059214909452) (lf 516143) (lf 516143)) (node (lf 7584161895) (lf 1044925280483409956) (lf 7584161895) (lf 7584161895)) (lf 3424567)) (node (node (lf 10773348927598900822020) (lf 123159664853078) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663115) (lf 1107975678689460260) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 1062968266563715152) (lf 16040943791) (lf 16040943791)) (lf 3416479)) (node (node (lf 91276186993368266130636814) (lf 1008916279773954100) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8191327264458147414166) (lf 118757658394704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1144050111280365750) (lf 819754099167117364))) (node (node (node (lf 2617434119) (lf 1135001673762045996) (lf 2617434119) (lf 2617434119)) (node (lf 106115288719541) (lf 1144052858850623612) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 1044912086343876620) (lf 1990885) (lf 1990885)) (lf 3260681)) (node (node (lf 99516071190675) (lf 900815593186852910) (lf 99516071190675) (lf 99516071190675)) (node (lf 140750441906360) (lf 1062934733740933134) (lf 140750441906360) (lf 140750441906360)) (node (lf 9224444023324234301610) (lf 9076897053841562697766) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391821)) (node (node (lf 12282290311) (lf 1008905284120641580) (lf 12282290311) (lf 12282290311)) (node (lf 16040681615) (lf 1071947981182058534) (lf 16040681615) (lf 16040681615)) (node (lf 62129454063665) (lf 1153056759033544792) (lf 62129454063665) (lf 62129454063665)) (lf 109960827043907)) (node (node (lf 1369155862660497452) (lf 900825490804768822) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 123159866687640) (lf 1130537661385048152) (lf 123159866687640) (lf 123159866687640)) (lf 1693418338862694456) (lf 1144014369366499382))) (node (node (node (lf 9597722763) (lf 123157517303862) (lf 9597722763) (lf 9597722763)) (node (lf 1548459) (lf 138001057775624) (lf 1548459) (lf 1548459)) (node (lf 15906709733) (lf 1153055654958497812) (lf 15906709733) (lf 15906709733)) (lf 3408159)) (node (node (lf 118207768879239) (lf 900819991233364022) (lf 118207768879239) (lf 118207768879239)) (node (lf 12027736542807803314182) (lf 738675561106538518) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823949) (lf 1062977062656868400) (lf 132507057823949) (lf 132507057823949)) (lf 3490135)) (node (node (lf 11745468587) (lf 8855355984270085161004) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 138004279394352) (lf 5839167571) (lf 5839167571)) (lf 16443662515) (lf 109962102767688)) (node (node (lf 64325255864357) (lf 918844288031883336) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827019) (lf 1108015258960576620) (lf 1827019) (lf 1827019)) (lf 141304224719069) (lf 109956800512067)))) (node (node (node (node (lf 1204357) (lf 139653010448510) (lf 1204357) (lf 1204357)) (node (lf 31339772698647) (lf 1008918480139419720) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 1062958370958917640) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 918828891648401540) (lf 1144026465202847820) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1024061) (lf 698139315498287116) (lf 1024061) (lf 1024061)) (node (lf 6912794663) (lf 972867685371478052) (lf 6912794663) (lf 6912794663)) (lf 3506479)) (node (node (lf 188431) (lf 1144024266716463176) (lf 188431) (lf 188431)) (node (lf 12101532535098593321030) (lf 90170356006948) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 13503521126143666995246) (lf 1062958370958999622) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3375473)) (node (node (lf 1062944631225090188) (lf 1008923975952810030) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748167) (lf 138001997496390) (lf 119311441748167) (lf 119311441748167)) (lf 8523800679) (lf 123156846370860))) (node (node (node (lf 1155205) (lf 131951597060208) (lf 1155205) (lf 1155205)) (node (lf 105015642742935) (lf 1080987069562355788) (lf 105015642742935) (lf 105015642742935)) (node (lf 140752589668568) (lf 1108015258624950280) (lf 140752589668568) (lf 140752589668568)) (lf 3162371)) (node (node (lf 1187980) (lf 105564660236332) (lf 1187980) (lf 1187980)) (node (lf 12953575599) (lf 1098963530625744908) (lf 12953575599) (lf 12953575599)) (node (lf 15638257865) (lf 1107975676206120996) (lf 15638257865) (lf 15638257865)) (lf 3440955)) (node (node (lf 12148056197) (lf 131956428963952) (lf 12148056197) (lf 12148056197)) (node (lf 12249052440094493458444) (lf 91269867372582) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17114718383) (lf 1108013059601662032) (lf 17114718383) (lf 17114718383)) (lf 3539325)) (node (node (lf 96218744414351) (lf 1008918478797242420) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 129752774836304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7986913385) (lf 123157383241780))) (node (node (node (lf 11208351879) (lf 123156980432942) (lf 11208351879) (lf 11208351879)) (node (lf 106115288719513) (lf 137998104625160) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892515) (lf 1153051256375050252) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 98966248267922) (lf 123156980498478) (lf 98966248267922) (lf 98966248267922)) (node (lf 15369609417) (lf 1107970730014720014) (lf 15369609417) (lf 15369609417)) (node (lf 68727060930637) (lf 1098979471933243440) (lf 68727060930637) (lf 68727060930637)) (lf 3178833)) (node (node (lf 12416508069) (lf 7379517379178834346028) (lf 12416508069) (lf 12416508069)) (node (lf 130856783528134) (lf 1130538757541249062) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192107241) (lf 9076897090125446414440) (lf 132507192107241) (lf 132507192107241)) (lf 138549405024380)) (node (node (lf 3691421747) (lf 1008916279908171830) (lf 3691421747) (lf 3691421747)) (node (lf 761939) (lf 1071984265065775208) (lf 761939) (lf 761939)) (lf 1040507) (lf 112163071557699))) (node (node (node (lf 1155085) (lf 112163072114764) (lf 1155085) (lf 1155085)) (node (lf 1564843) (lf 16844980232) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 1107967979624464406) (lf 16443613413) (lf 16443613413)) (lf 3195173)) (node (node (lf 963853893275631750) (lf 1080963976328511542) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13490512007) (lf 85222217875478) (lf 13490512007) (lf 13490512007)) (node (lf 132507057627309) (lf 1108015258624950320) (lf 132507057627309) (lf 132507057627309)) (lf 3440987)) (node (node (lf 15772016811) (lf 1135030262943416364) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 138004682096688) (lf 16309182611) (lf 16309182611)) (lf 9224480056519836713138) (lf 15033630787)) (node (node (lf 93091568025198314593222676) (lf 1080973874617516104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056403) (lf 1108016360619688046) (lf 2056403) (lf 2056403)) (lf 9445872513900345131196) (lf 1144024264971190339))))) (node (node (node (node (node (lf 90117) (lf 117653516222531) (lf 90117) (lf 90117)) (node (lf 134702322458773) (lf 15033958484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 140754334679156) (lf 1810525) (lf 1810525)) (lf 14093884496544902529086)) (node (node (lf 9887797121270128132100) (lf 138551351181436) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056371) (lf 129752774836232) (lf 2056371) (lf 2056371)) (node (lf 1876133) (lf 9076843001849941131286) (lf 1876133) (lf 1876133)) (lf 3227943)) (node (node (lf 119309428007063) (lf 12886147156) (lf 119309428007063) (lf 119309428007063)) (node (lf 1646665) (lf 1130531059885998102) (lf 1646665) (lf 1646665)) (node (lf 9298240007368016167084) (lf 140753998102576) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195235)) (node (node (lf 26941055082509) (lf 8855256906177794457646) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 17181138992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329169461) (lf 139648178307139))) (node (node (node (lf 1204363) (lf 1144052852273938499) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407855654) (lf 1008923977697640520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843423) (lf 127550328799240) (lf 1843423) (lf 1843423)) (lf 141304358904001)) (node (node (lf 9731956875) (lf 123159664787542) (lf 9731956875) (lf 9731956875)) (node (lf 16980091061) (lf 85221546786828) (lf 16980091061) (lf 16980091061)) (node (lf 16577847527) (lf 1107975676205858852) (lf 16577847527) (lf 16577847527)) (lf 3375413)) (node (node (lf 1368227) (lf 1135019266484961356) (lf 1368227) (lf 1368227)) (node (lf 15638143177) (lf 1130531060825522212) (lf 15638143177) (lf 15638143177)) (node (lf 140203907735783) (lf 8707908146763358076998) (lf 140203907735783) (lf 140203907735783)) (lf 3375481)) (node (node (lf 61026184060971) (lf 8855256909476329340980) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441649815) (lf 1071965573368102982) (lf 119311441649815) (lf 119311441649815)) (lf 140204310421719) (lf 819750800632234030))) (node (node (node (lf 1006706695) (lf 819749699845537836) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925142) (lf 139653010145364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 827427) (lf 7969732107153134878732) (lf 827427) (lf 827427)) (lf 3449251)) (node (node (lf 14161207443) (lf 123156846280748) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744825) (lf 747682759824424974) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449976939) (lf 9076861023945032040484) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 1144052854018785404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980237) (lf 137999850012710) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946225) (lf 1108019656671526992) (lf 62129856946225) (lf 62129856946225)) (lf 3473791)) (node (node (lf 855780147877691534) (lf 1008923976355463220) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973385289) (lf 138005219033168) (lf 5973385289) (lf 5973385289)) (lf 7986683961) (lf 105565331415094))) (node (node (node (lf 145136138895364) (lf 963869285968166964) (lf 145136138895364) (lf 145136138895364)) (node (lf 12953526425) (lf 90170355646472) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 738671708118220820) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 5838659603) (lf 900818891721736244) (lf 5838659603) (lf 5838659603)) (node (lf 13691846788) (lf 85222083919892) (lf 13691846788) (lf 13691846788)) (node (lf 110016382146554406048989228) (lf 140750776483888) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391829)) (node (node (lf 127555698213028) (lf 900814489111822380) (lf 127555698213028) (lf 127555698213028)) (node (lf 62127843418185) (lf 108862053597232) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990184) (lf 1153055660864077932) (lf 132507124990184) (lf 132507124990184)) (lf 98966986489908)) (node (node (lf 16308953267) (lf 123157516812342) (lf 16308953267) (lf 16308953267)) (node (lf 12765696389844770111562) (lf 140753058881640) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 2072701) (lf 15033958563)))) (node (node (node (node (lf 90119) (lf 138546787287107) (lf 90119) (lf 90119)) (node (lf 9002839869819446395028) (lf 1080981571198910550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369933) (lf 90163174998024) (lf 8389369933) (lf 8389369933)) (lf 141304358953199)) (node (node (lf 112709673787525) (lf 1080973871396290632) (lf 112709673787525) (lf 112709673787525)) (node (lf 9224227824150015983770) (lf 134150821412872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274567) (lf 9076897045045469675542) (lf 7047274567) (lf 7047274567)) (lf 3375405)) (node (node (lf 972878684850667668) (lf 138551351246972) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57730333745223) (lf 140754333909014) (lf 57730333745223) (lf 57730333745223)) (node (lf 9298240007367613317292) (lf 140749837041720) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3309929)) (node (node (lf 90671650296583557193433100) (lf 1135012670891589678) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1761367) (lf 972878684984377400) (lf 1761367) (lf 1761367)) (lf 1135041812513980596) (lf 819749701120606252))) (node (node (node (lf 872488965) (lf 100065759854646) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 1135030264822464584) (lf 101717107957927) (lf 101717107957927)) (node (lf 2089183) (lf 17180524552) (lf 2089183) (lf 2089183)) (lf 141304224555201)) (node (node (lf 11745222795) (lf 131956428898416) (lf 11745222795) (lf 11745222795)) (node (lf 4228309039) (lf 85221547048972) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 8707755005684329529380) (lf 16577781927) (lf 16577781927)) (lf 3522869)) (node (node (lf 10773132750418740527108) (lf 131951596798036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679563) (lf 1130534359360454692) (lf 1679563) (lf 1679563)) (node (lf 16175194287) (lf 9003074066341757288518) (lf 16175194287) (lf 16175194287)) (lf 3219847)) (node (node (lf 25841409253391) (lf 1135012671294242868) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804653068487) (lf 1130538759688732742) (lf 135804653068487) (lf 135804653068487)) (lf 140204310323383) (lf 123156980588590))) (node (node (node (lf 1543626759) (lf 94567664353324) (lf 1543626759) (lf 1543626759)) (node (lf 1515577) (lf 9372026971011221946454) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 8560181039900245147660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 3556941843) (lf 810743600639279150) (lf 3556941843) (lf 3556941843)) (node (lf 1153027620231151800) (lf 85221681266702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943819) (lf 9003074048749571244070) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 10847144912192639614982) (lf 8855220876281263800364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1062970472097464460) (lf 1130531060959739942) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 1153049062452035672) (lf 62129722695761) (lf 62129722695761)) (lf 95668451541038)) (node (node (lf 1071961176664227982) (lf 1144037462735044660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441666201) (lf 1130533263338471512) (lf 119311441666201) (lf 119311441666201)) (lf 7047159865) (lf 123157516673078))) (node (node (node (lf 145140366778374) (lf 900819990696493110) (lf 145140366778374) (lf 145140366778374)) (node (lf 11585104751533025017898) (lf 10402267144) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7852630117) (lf 9002983966861419020308) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 100615582834835) (lf 1135006072345428020) (lf 100615582834835) (lf 100615582834835)) (node (lf 1630279) (lf 1062934734143586324) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 17180524592) (lf 139104127639757) (lf 139104127639757)) (lf 3359063)) (node (node (lf 15570763940) (lf 9371846803936382615596) (lf 15570763940) (lf 15570763940)) (node (lf 184725470322760) (lf 118757658394672) (lf 184725470322760) (lf 184725470322760)) (node (lf 1990771) (lf 1153056760912593012) (lf 1990771) (lf 1990771)) (lf 12886237336)) (node (node (lf 64325255864371) (lf 1135030263614505014) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056413) (lf 1099008061853302892) (lf 2056413) (lf 2056413)) (lf 14020088513050138345532) (lf 138551351017539)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144031961552699459) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772796967) (lf 139653010686078) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 108857020432392) (lf 16980386013) (lf 16980386013)) (lf 9445881521099734106302)) (node (node (lf 918813498284261508) (lf 123158993698892) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8389107765) (lf 17181138952) (lf 8389107765) (lf 8389107765)) (node (lf 7449927719) (lf 828752495148138532) (lf 7449927719) (lf 7449927719)) (lf 3359023)) (node (node (lf 1269899) (lf 123158725328968) (lf 1269899) (lf 1269899)) (node (lf 48933703852041) (lf 137999715532836) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291503) (lf 1153055657374416952) (lf 69826438291503) (lf 69826438291503)) (lf 3162479)) (node (node (lf 130303739076749) (lf 9371846805035894243374) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151174) (lf 1130538758749208632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 138554908639412) (lf 918828892922937388))) (node (node (node (lf 2483200005) (lf 10201727060) (lf 2483200005) (lf 2483200005)) (node (lf 135802102669463) (lf 9372081006510169096264) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709958095064) (lf 1099005860212703240) (lf 123709958095064) (lf 123709958095064)) (lf 1157564759124213952)) (node (node (lf 9731948684) (lf 1144046256412147824) (lf 9731948684) (lf 9731948684)) (node (lf 8523341871) (lf 1062934733606715404) (lf 8523341871) (lf 8523341871)) (node (lf 7584161865) (lf 1062939679261327396) (lf 7584161865) (lf 7584161865)) (lf 3178809)) (node (node (lf 12148121765) (lf 1080981568514555990) (lf 12148121765) (lf 12148121765)) (node (lf 1679437) (lf 1130538757407031332) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 1062977062656868432) (lf 17114718439) (lf 17114718439)) (lf 3441021)) (node (node (lf 91277957943850287122169894) (lf 8855337974269622157364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061571222) (lf 138003205521488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1144050111280234678) (lf 105565197197364))) (node (node (node (lf 4764917767) (lf 1144008873016803372) (lf 4764917767) (lf 4764917767)) (node (lf 12416639157) (lf 9372081028500401651824) (lf 12416639157) (lf 12416639157)) (node (lf 1876131) (lf 1062926485121794060) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 99516071190661) (lf 918829991696367662) (lf 99516071190661) (lf 99516071190661)) (node (lf 581699) (lf 1071941932995690510) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1153055656166457382) (lf 1941613) (lf 1941613)) (lf 3440973)) (node (node (lf 15503646887) (lf 8855247897879028072492) (lf 15503646887) (lf 15503646887)) (node (lf 16040845511) (lf 1130534359494672422) (lf 16040845511) (lf 16040845511)) (node (lf 13577312605488510992464) (lf 8781713156148537688168) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 131951059927075)) (node (node (lf 167133284016174) (lf 123158188703798) (lf 167133284016174) (lf 167133284016174)) (node (lf 119311374549144) (lf 140754334449752) (lf 119311374549144) (lf 119311374549144)) (lf 1693418338057388088) (lf 109964048269347))) (node (node (node (lf 11476770955) (lf 1080963975791640630) (lf 11476770955) (lf 11476770955)) (node (lf 1548443) (lf 108862053597192) (lf 1548443) (lf 1548443)) (node (lf 16443580645) (lf 738672805482364950) (lf 16443580645) (lf 16443580645)) (lf 3440927)) (node (node (lf 118209782161559) (lf 100065759363126) (lf 118209782161559) (lf 118209782161559)) (node (lf 98531217821732469624815622) (lf 1130493676490096662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823917) (lf 1071984262045827120) (lf 132507057823917) (lf 132507057823917)) (lf 3277145)) (node (node (lf 11611234443) (lf 123156845723692) (lf 11611234443) (lf 11611234443)) (node (lf 5704933395) (lf 129752774836272) (lf 5704933395) (lf 5704933395)) (lf 16577880275) (lf 10939990100)) (node (node (lf 64324987297813) (lf 109964048367688) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 1130538762238869612) (lf 2056415) (lf 2056415)) (lf 141304224719037) (lf 963880277192015939)))) (node (node (node (node (lf 1335429) (lf 139653010145347) (lf 1335429) (lf 1335429)) (node (lf 65424767508519) (lf 123158724771912) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523604055) (lf 1098987168514752520) (lf 8523604055) (lf 8523604055)) (lf 141304359002353)) (node (node (lf 1171471) (lf 117657408553044) (lf 1171471) (lf 1171471)) (node (lf 12953559221) (lf 698140415009931276) (lf 12953559221) (lf 12953559221)) (node (lf 16040927463) (lf 1044925280483147812) (lf 16040927463) (lf 16040927463)) (lf 3178801)) (node (node (lf 1288081174635397134) (lf 112160387268684) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12101532535098593320968) (lf 137999715794980) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 13503584177088541573166) (lf 1098987168514834502) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3408241)) (node (node (lf 1062952877763674252) (lf 1080987067549089838) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804250415315) (lf 1044943975603830854) (lf 135804250415315) (lf 135804250415315)) (lf 8523800663) (lf 1080958479508570156))) (node (node (node (lf 11074183301) (lf 138548666826876) (lf 11074183301) (lf 11074183301)) (node (lf 135802505322663) (lf 1135030265090900044) (lf 135802505322663) (lf 135802505322663)) (node (lf 140752589652184) (lf 140753998102536) (lf 140752589652184) (lf 140752589652184)) (lf 3187075)) (node (node (lf 1204243) (lf 900814493675225132) (lf 1204243) (lf 1204243)) (node (lf 17114341567) (lf 1130537656284774412) (lf 17114341567) (lf 17114341567)) (node (lf 16175145189) (lf 140748494864420) (lf 16175145189) (lf 16175145189)) (lf 3473723)) (node (node (lf 15369412773) (lf 138553498730620) (lf 15369412773) (lf 15369412773)) (node (lf 12249124497688531386380) (lf 137999849750566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9372026984762366017710) (lf 140753058463824) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359103)) (node (node (lf 131403384971431) (lf 8855355988668131672116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777753) (lf 138004547862608) (lf 1777753) (lf 1777753)) (lf 7986913369) (lf 123157382455348))) (node (node (node (lf 13355835527) (lf 105565197041716) (lf 13355835527) (lf 13355835527)) (node (lf 12416639129) (lf 85221680726024) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 738668407435853838) (lf 1990891) (lf 1990891)) (lf 3162383)) (node (node (lf 98966046916740) (lf 1080959578282000430) (lf 98966046916740) (lf 98966046916740)) (node (lf 13758963845) (lf 747682760227078164) (lf 13758963845) (lf 13758963845)) (node (lf 68727060930605) (lf 1107986671322202160) (lf 68727060930605) (lf 68727060930605)) (lf 3244369)) (node (node (lf 15637733541) (lf 1008906383632285740) (lf 15637733541) (lf 15637733541)) (node (lf 122059348295822) (lf 140748629696550) (lf 122059348295822) (lf 122059348295822)) (node (lf 141303419363565) (lf 1153055660595642472) (lf 141303419363565) (lf 141303419363565)) (lf 139648916652158)) (node (node (lf 12282405043) (lf 8855337975369133785142) (lf 12282405043) (lf 12282405043)) (node (lf 761931) (lf 1130534363923857512) (lf 761931) (lf 761931)) (lf 2072827) (lf 12886237268))) (node (node (node (lf 3020005387) (lf 12886081620) (lf 3020005387) (lf 3020005387)) (node (lf 1564827) (lf 118757658394632) (lf 1564827) (lf 1564827)) (node (lf 1941733) (lf 140747555078166) (lf 1941733) (lf 1941733)) (lf 3227941)) (node (node (lf 963870386017198226) (lf 1135007171857055798) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 118210990497927) (lf 137998776008726) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127590605) (lf 140753326932016) (lf 139104127590605) (lf 139104127590605)) (lf 3490139)) (node (node (lf 8633859947400709554314) (lf 1144037462198173740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133055269986450) (lf 134150821412912) (lf 133055269986450) (lf 133055269986450)) (lf 2007157) (lf 131952335323248)) (node (node (lf 101716973625493) (lf 1135017070146060360) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728667) (lf 1130538762373087342) (lf 1728667) (lf 1728667)) (lf 9445872513900345000124) (lf 112155823800387))))) (node (node (node (node (node (lf 155653) (lf 15033073731) (lf 155653) (lf 155653)) (node (lf 6936804533563976614036) (lf 131954281152596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820749) (lf 140754334695542) (lf 6241820749) (lf 6241820749)) (lf 14093884496544902398014)) (node (node (lf 95117487743115) (lf 139650862809214) (lf 95117487743115) (lf 95117487743115)) (node (lf 1400987) (lf 138004547862536) (lf 1400987) (lf 1400987)) (node (lf 1892455) (lf 9076861016248450646038) (lf 1892455) (lf 1892455)) (lf 3260711)) (node (node (lf 119309428007061) (lf 117660630319190) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933703852103) (lf 1062934734277804054) (lf 48933703852103) (lf 48933703852103)) (node (lf 8855504637150434525356) (lf 1044936275599687736) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3342691)) (node (node (lf 59926672416805) (lf 9371765740242601426990) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623764) (lf 17181925424) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 139104664576181) (lf 783720904101576748))) (node (node (node (lf 1335443) (lf 94568201715756) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855638) (lf 9298122893429356281928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17114603743) (lf 129749620490248) (lf 17114603743) (lf 17114603743)) (lf 141304358772929)) (node (node (lf 96216999387271) (lf 1080981567977685078) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980091053) (lf 828747552983023628) (lf 16980091053) (lf 16980091053)) (node (lf 16040911047) (lf 140748494602276) (lf 16040911047) (lf 16040911047)) (lf 3391797)) (node (node (lf 1400995) (lf 1144026465739718732) (lf 1400995) (lf 1400995)) (node (lf 127557845983430) (lf 1062939682415673380) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175194343) (lf 9003056051943247773766) (lf 16175194343) (lf 16175194343)) (lf 3424633)) (node (node (lf 26941189316623) (lf 900825490670551092) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 1130534361642156102) (lf 135804250415255) (lf 135804250415255)) (lf 140204310421687) (lf 819750794189783086))) (node (node (node (lf 1543577607) (lf 105564660170796) (lf 1543577607) (lf 1543577607)) (node (lf 9076626847213796245654) (lf 1080987070233444438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 876647) (lf 891789696731316236) (lf 876647) (lf 876647)) (lf 3482023)) (node (node (lf 14161436819) (lf 1080958478770372652) (lf 14161436819) (lf 14161436819)) (node (lf 141300197728441) (lf 85221681004558) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 1153055656032239652) (lf 16040960235) (lf 16040960235)) (lf 3211591)) (node (node (lf 1368103) (lf 6641611587432091074604) (lf 1368103) (lf 1368103)) (node (lf 15906611405) (lf 972868789379727398) (lf 15906611405) (lf 15906611405)) (node (lf 62129856913489) (lf 140753863868496) (lf 62129856913489) (lf 62129856913489)) (lf 3506559)) (node (node (lf 1071961176664260774) (lf 8855401024664405458996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549287205854937160) (lf 17181925456) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 7852597337) (lf 900819985864613942))) (node (node (node (lf 1188989884648439812) (lf 123157383086132) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 499755) (lf 137999715434504) (lf 499755) (lf 499755)) (node (lf 7315726437) (lf 1098959680723877908) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 5838659591) (lf 963869286505037876) (lf 5838659591) (lf 5838659591)) (node (lf 125358017413252) (lf 972862741596012564) (lf 125358017413252) (lf 125358017413252)) (node (lf 139104396091627) (lf 127550328799280) (lf 139104396091627) (lf 139104396091627)) (lf 3424597)) (node (node (lf 15570616484) (lf 1008916279237083180) (lf 15570616484) (lf 15570616484)) (node (lf 184723389907016) (lf 138001997414448) (lf 184723389907016) (lf 184723389907016)) (node (lf 140753663541484) (lf 1153056760375722092) (lf 140753663541484) (lf 140753663541484)) (lf 98966247596084)) (node (node (lf 8929043885775664726162) (lf 1008923976489680950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 140754334580840) (lf 1827037) (lf 1827037)) (lf 14020088513050675347548) (lf 15033958467)))) (node (node (node (node (lf 155659) (lf 139646433132611) (lf 155659) (lf 155659)) (node (lf 9002857884217955877012) (lf 1135024766727454806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761933) (lf 90165322481672) (lf 761933) (lf 761933)) (lf 141304358953183)) (node (node (lf 112711552868493) (lf 1135017066924834888) (lf 112711552868493) (lf 112711552868493)) (node (lf 1548349) (lf 138005084798984) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 1153056754604359702) (lf 7047274535) (lf 7047274535)) (lf 3391789)) (node (node (lf 118759605084310) (lf 139650862874750) (lf 118759605084310) (lf 118759605084310)) (node (lf 48933166964745) (lf 747687708499165220) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 9076861034940148318264) (lf 1957999) (lf 1957999)) (lf 3342697)) (node (node (lf 90673421238059478307651620) (lf 7896107279136445759534) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426915254343) (lf 1062950677531951160) (lf 65426915254343) (lf 65426915254343)) (lf 138554908754100) (lf 105564660326444))) (node (node (node (lf 1409359877) (lf 12886147216) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 1144037464077221960) (lf 105015777091751) (lf 105015777091751)) (node (lf 141302345490649) (lf 1044953867785797640) (lf 141302345490649) (lf 141302345490649)) (lf 141303419248833)) (node (node (lf 11745222791) (lf 138553498665084) (lf 11745222791) (lf 11745222791)) (node (lf 516151) (lf 972862741059141644) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1153030367264423972) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 10773348927599370608674) (lf 138548666662996) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13758980235) (lf 1098968479434702884) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 9076861042636729712710) (lf 17114718443) (lf 17114718443)) (lf 3375485)) (node (node (lf 34637770711055) (lf 7527172400960118521908) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116066455) (lf 140750777180230) (lf 135804116066455) (lf 135804116066455)) (lf 140204310192311) (lf 1080959579020197934))) (node (node (node (lf 2617368583) (lf 123156846215212) (lf 2617368583) (lf 2617368583)) (node (lf 3825655861) (lf 1135039062526099568) (lf 3825655861) (lf 3825655861)) (node (lf 1892581) (lf 8707754992490189996044) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 5704425477) (lf 819750799894036526) (lf 5704425477) (lf 5704425477)) (node (lf 140750441922748) (lf 137998239399950) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040943787) (lf 9076861025044543668262) (lf 16040943787) (lf 16040943787)) (lf 3408201)) (node (node (lf 12282355879) (lf 7379508371979579588652) (lf 12282355879) (lf 12282355879)) (node (lf 16040681671) (lf 1062940781927301158) (lf 16040681671) (lf 16040681671)) (node (lf 62129722695729) (lf 9076861052532334362712) (lf 62129722695729) (lf 62129722695729)) (lf 100066498052150)) (node (node (lf 62125695688749) (lf 9298239976024551850036) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709622395033) (lf 1071975468972752984) (lf 123709622395033) (lf 123709622395033)) (lf 1693418338862825560) (lf 1135007172595253302))) (node (node (node (lf 145140366778372) (lf 918834389206007862) (lf 145140366778372) (lf 145140366778372)) (node (lf 1564861) (lf 16844718088) (lf 1564861) (lf 1564861)) (node (lf 7315693605) (lf 9076843000750429503508) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 118207768879251) (lf 1144013271600185396) (lf 118207768879251) (lf 118207768879251)) (node (lf 56630687899719) (lf 1071941933398343700) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127639725) (lf 1062968266563715120) (lf 139104127639725) (lf 139104127639725)) (lf 3408215)) (node (node (lf 1400875) (lf 918828887621337132) (lf 1400875) (lf 1400875)) (node (lf 1513271052884082760) (lf 138003205521456) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 16577896691) (lf 12886147139)) (node (node (lf 29140480991253) (lf 1144037462869262390) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810587) (lf 1130537662727225452) (lf 1810587) (lf 1810587)) (lf 114852565098911132447113276) (lf 139650862964862)))) (node (node (node (node (lf 1106053) (lf 131956429054064) (lf 1106053) (lf 1106053)) (node (lf 31339772796951) (lf 1135039060378615920) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353229) (lf 972886377069330440) (lf 16980353229) (lf 16980353229)) (lf 9445881521099733975230)) (node (node (lf 918828891648401546) (lf 1080976070419546188) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 499757) (lf 17181925384) (lf 499757) (lf 499757)) (node (lf 7986798663) (lf 891802890870849572) (lf 7986798663) (lf 7986798663)) (lf 3408175)) (node (node (lf 172045) (lf 1080973871933161544) (lf 172045) (lf 172045)) (node (lf 57729796874249) (lf 891802896575283236) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584177088541573222) (lf 972886377069412422) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3285391)) (node (node (lf 846771849111306380) (lf 1008918478394589230) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103366625961301253300994070) (lf 140754334187576) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2023543) (lf 94568939421740))) (node (node (node (lf 10000375941) (lf 117657945899094) (lf 10000375941) (lf 10000375941)) (node (lf 100617327796375) (lf 123158993207372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1153045214564942040) (lf 1108013059601661960) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1157564758318907584)) (node (node (lf 9731948684) (lf 783720903363379244) (lf 9731948684) (lf 9731948684)) (node (lf 1040447) (lf 1130533258238197772) (lf 1040447) (lf 1040447)) (node (lf 13282160193960349040712) (lf 1071946878650286116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359035)) (node (node (lf 11611185285) (lf 1135024764043100246) (lf 11611185285) (lf 11611185285)) (node (lf 59928820162573) (lf 140748495478820) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773452463) (lf 1071984262045827152) (lf 140203773452463) (lf 140203773452463)) (lf 3473789)) (node (node (lf 91277957943850287122169870) (lf 9298059832039456702516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076770979996205891734) (lf 127553751547984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1112522164304265398) (lf 98966985932852))) (node (node (node (lf 4765048839) (lf 900815592649981998) (lf 4765048839) (lf 4765048839)) (node (lf 101717107974297) (lf 129752774959212) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925351) (lf 8707836057283482812428) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 95667712852014) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 614467) (lf 1130534357884059662) (lf 614467) (lf 614467)) (node (lf 62129722712141) (lf 1062950674377408560) (lf 62129722712141) (lf 62129722712141)) (lf 3457357)) (node (node (lf 100617059360903) (lf 9297969755648862617644) (lf 100617059360903) (lf 100617059360903)) (node (lf 14966907023) (lf 1098969578946330662) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488242360368) (lf 9076861061328427384936) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 131952335257712)) (node (node (lf 167133284016172) (lf 1080969475899916342) (lf 167133284016172) (lf 167133284016172)) (node (lf 123159866572952) (lf 1062977065811017832) (lf 123159866572952) (lf 123159866572952)) (lf 1693417238545760312) (lf 109964049014856))) (node (node (node (lf 11476787339) (lf 1144014370574942262) (lf 11476787339) (lf 11476787339)) (node (lf 2056381) (lf 138001997414408) (lf 2056381) (lf 2056381)) (node (lf 1908965) (lf 738672807629848598) (lf 1908965) (lf 1908965)) (lf 3490079)) (node (node (lf 118209782145171) (lf 963870386016665654) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027736550504384708614) (lf 747682760361295894) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091597) (lf 140753058463792) (lf 139104396091597) (lf 139104396091597)) (lf 3359067)) (node (node (lf 15772000427) (lf 1008923975818592300) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 138004547862576) (lf 16309215443) (lf 16309215443)) (lf 16577880243) (lf 10201235523)) (node (node (lf 93091568025198314593337380) (lf 963880284305670216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826971) (lf 1099009161364930670) (lf 1826971) (lf 1826971)) (lf 141304224653501) (lf 1135017065582231619)))) (node (node (node (node (lf 1138823) (lf 1135039055815114819) (lf 1138823) (lf 1138823)) (node (lf 65424767508503) (lf 1080973869248577608) (lf 65424767508503) (lf 65424767508503)) (node (lf 778327) (lf 1107994367903711240) (lf 778327) (lf 778327)) (lf 141304359002337)) (node (node (lf 3154239499) (lf 15033565268) (lf 3154239499) (lf 3154239499)) (node (lf 12953559213) (lf 738675560435449868) (lf 12953559213) (lf 12953559213)) (node (lf 16577798375) (lf 1062939679261065252) (lf 16577798375) (lf 16577798375)) (lf 3211569)) (node (node (lf 303139) (lf 963882480644571212) (lf 303139) (lf 303139)) (node (lf 14564270279) (lf 972867689868099620) (lf 14564270279) (lf 14564270279)) (node (lf 13503584177088541540398) (lf 1107994367903793222) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3457393)) (node (node (lf 1062952877763625100) (lf 1135030263077634094) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441748119) (lf 1130531063107223622) (lf 119311441748119) (lf 119311441748119)) (lf 8523800631) (lf 1135001675037114412))) (node (node (node (lf 1220741) (lf 139648178454654) (lf 1220741) (lf 1220741)) (node (lf 135801968320663) (lf 1144037464345657420) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 738667307924226060) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 1543675923) (lf 918828892184739884) (lf 1543675923) (lf 1543675923)) (node (lf 12819292335) (lf 1107970729880502284) (lf 12819292335) (lf 12819292335)) (node (lf 15638241481) (lf 8707836070477622345764) (lf 15638241481) (lf 15638241481)) (lf 3522875)) (node (node (lf 15369281669) (lf 139653010358398) (lf 15369281669) (lf 15369281669)) (node (lf 12249124504285601153036) (lf 891803996086911014) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1974385) (lf 1071986461069115472) (lf 1974385) (lf 1974385)) (lf 3383707)) (node (node (lf 131403384971407) (lf 9298077846437966217268) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106603593) (lf 130852286480464) (lf 48934106603593) (lf 48934106603593)) (lf 7986913337) (lf 1080962877555081268))) (node (node (node (lf 11208417415) (lf 900818891184865332) (lf 11208417415) (lf 11208417415)) (node (lf 12953526453) (lf 85222083428360) (lf 12953526453) (lf 12953526453)) (node (lf 1925283) (lf 738668409583337486) (lf 1925283) (lf 1925283)) (lf 3244303)) (node (node (lf 98966248267908) (lf 1135002773810544686) (lf 98966248267908) (lf 98966248267908)) (node (lf 15369576581) (lf 1130494775867523092) (lf 15369576581) (lf 15369576581)) (node (lf 62129722466349) (lf 140749836845104) (lf 62129722466349) (lf 62129722466349)) (lf 3293521)) (node (node (lf 15637880999) (lf 900825490133680172) (lf 15637880999) (lf 15637880999)) (node (lf 130855441318030) (lf 140754334040102) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419363561) (lf 1153056760107286632) (lf 141303419363561) (lf 141303419363561)) (lf 139647641436227)) (node (node (lf 12148170899) (lf 9298059833138968330294) (lf 12148170899) (lf 12148170899)) (node (lf 778323) (lf 1099005862830047336) (lf 778323) (lf 778323)) (lf 2089211) (lf 12885590083))) (node (node (node (lf 5167489035) (lf 117660630253654) (lf 5167489035) (lf 5167489035)) (node (lf 2056383) (lf 138003205521416) (lf 2056383) (lf 2056383)) (node (lf 15906676901) (lf 1044917583902015510) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 963870386017198214) (lf 1144014371111813174) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 15503909063) (lf 891797948437413910) (lf 15503909063) (lf 15503909063)) (node (lf 139104127590573) (lf 140753461166128) (lf 139104127590573) (lf 139104127590573)) (lf 3318163)) (node (node (lf 1417261) (lf 1008905284254859310) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 138005084799024) (lf 64327403610133) (lf 64327403610133)) (lf 8389566549) (lf 138549405089916)) (node (node (lf 134702591025317) (lf 1144024269400817736) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056395) (lf 140753461534830) (lf 2056395) (lf 2056395)) (lf 9445872513899808129212) (lf 963882476215304259))))) (node (node (node (node (node (lf 286725) (lf 131948912214083) (lf 286725) (lf 286725)) (node (lf 9002857885867424759972) (lf 138551351017556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369941) (lf 891789696731021320) (lf 8389369941) (lf 8389369941)) (lf 14093884496544365527102)) (node (node (lf 112709673787531) (lf 963880281084444744) (lf 112709673787531) (lf 112709673787531)) (node (lf 2056363) (lf 130852286480392) (lf 2056363) (lf 2056363)) (node (lf 7449944167) (lf 9076870023447705403414) (lf 7449944167) (lf 7449944167)) (lf 3309863)) (node (node (lf 101165338640532) (lf 15033958552) (lf 101165338640532) (lf 101165338640532)) (node (lf 57729796874311) (lf 1071941933532561430) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007368015970476) (lf 1062950674377605176) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178857)) (node (node (lf 59926672416781) (lf 900825490267897902) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509879316) (lf 1130512370469748792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 139104664461493) (lf 810742501865848876))) (node (node (node (lf 729663413244969092) (lf 95667713343534) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 93696104703966975552176150) (lf 9371909869724328706120) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827031) (lf 134148203872264) (lf 1827031) (lf 1827031)) (lf 141304224686305)) (node (node (lf 9731956871) (lf 1135024763506229334) (lf 9731956871) (lf 9731956871)) (node (lf 1135012671898681516) (lf 891797947766325260) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16040911015) (lf 828752496758816804) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 1466531) (lf 117657945423956) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1130533259848810532) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 9076843028238220197958) (lf 17114734831) (lf 17114734831)) (lf 3449251)) (node (node (lf 61026184060967) (lf 123158188687412) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116164807) (lf 1130537660177088582) (lf 135804116164807) (lf 135804116164807)) (lf 135805995245751) (lf 105564794544174))) (node (node (node (lf 2617319431) (lf 900814493138354220) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 1135030265761988694) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843843) (lf 76971183046668) (lf 843843) (lf 843843)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1135001674298916908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115624304824) (lf 137998239137806) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726091) (lf 1098969576328527910) (lf 15906726091) (lf 15906726091)) (lf 3227975)) (node (node (lf 10846928735012479320070) (lf 7379481350381815316524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832738445) (lf 1130522264866586662) (lf 14832738445) (lf 14832738445)) (node (lf 62129856913457) (lf 140753998102608) (lf 62129856913457) (lf 62129856913457)) (lf 3539327)) (node (node (lf 1071952929991475342) (lf 1080987067951743028) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709622509769) (lf 1130531064315183192) (lf 123709622509769) (lf 123709622509769)) (lf 7852597305) (lf 963870386754863158))) (node (node (node (lf 1188989884648439812) (lf 1135006071808557108) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516147) (lf 91269867290632) (lf 516147) (lf 516147)) (node (lf 7852597349) (lf 1044916484390387732) (lf 7852597349) (lf 7852597349)) (lf 3440925)) (node (node (lf 5838921751) (lf 123157383151668) (lf 5838921751) (lf 5838921751)) (node (lf 15302459524) (lf 1044920335634071572) (lf 15302459524) (lf 15302459524)) (node (lf 132507057873101) (lf 129749620490288) (lf 132507057873101) (lf 132507057873101)) (lf 3490133)) (node (node (lf 127555698213028) (lf 8855337969871575646252) (lf 127555698213028) (lf 127555698213028)) (node (lf 1513271052884082760) (lf 10402529328) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140753663541480) (lf 9076897093423981297774) (lf 140753663541480) (lf 140753663541480)) (lf 100066498117686)) (node (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 1071986464089030764) (lf 1810643) (lf 1810643)) (lf 14020088513050675347516) (lf 131954281152579)))) (node (node (node (node (lf 286739) (lf 1080981565829988419) (lf 286739) (lf 286739)) (node (lf 9002857885867424645268) (lf 131956429291632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1024093) (lf 127550328537096) (lf 1024093) (lf 1024093)) (lf 140204310388927)) (node (node (lf 112711552835717) (lf 1144024266179592264) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074925) (lf 135250333057032) (lf 4094074925) (lf 4094074925)) (node (lf 7986864231) (lf 747687701318516772) (lf 7986864231) (lf 7986864231)) (lf 3457325)) (node (node (lf 118759605084308) (lf 918844285347528776) (lf 118759605084308) (lf 118759605084308)) (node (lf 57729259986953) (lf 1130494776941264932) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574827) (lf 1153051259327840312) (lf 69826572574827) (lf 69826572574827)) (lf 3195245)) (node (node (lf 90673421238059478307651596) (lf 1008916279371300910) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106488855) (lf 1098979474550980664) (lf 48934106488855) (lf 48934106488855)) (lf 134706416615604) (lf 900814494413422636))) (node (node (node (lf 2483101701) (lf 109961364504648) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 9298239987019668127816) (lf 101717107859607) (lf 101717107859607)) (node (lf 141302345474265) (lf 1062968266563715080) (lf 141302345474265) (lf 141302345474265)) (lf 1157564759124345056)) (node (node (lf 783705509597364358) (lf 139653010292862) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8523341879) (lf 1044920335097200652) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 972867685371740196) (lf 1908841) (lf 1908841)) (lf 3408183)) (node (node (lf 10773348923200854310916) (lf 139648178307156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1925323) (lf 1130537657895387172) (lf 1925323) (lf 1925323)) (node (lf 140203773485231) (lf 1044953867785797712) (lf 140203773485231) (lf 140203773485231)) (lf 3391869)) (node (node (lf 61026049777679) (lf 900818887158333492) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 140754334302278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144050111280365782) (lf 1144009973803499566))) (node (node (node (lf 4764852231) (lf 1080958478233501740) (lf 4764852231) (lf 4764852231)) (node (lf 171527639580724) (lf 1144046261780856944) (lf 171527639580724) (lf 171527639580724)) (node (lf 1925349) (lf 1153030365653811212) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 5704687637) (lf 105564794454062) (lf 5704687637) (lf 5704687637)) (node (lf 140750441922744) (lf 1044920335231418382) (lf 140750441922744) (lf 140750441922744)) (node (lf 15772246187) (lf 1153051258119880742) (lf 15772246187) (lf 15772246187)) (lf 3424585)) (node (node (lf 11745419399) (lf 7527082324569524437036) (lf 11745419399) (lf 11745419399)) (node (lf 13624729743) (lf 1130533259983028262) (lf 13624729743) (lf 13624729743)) (node (lf 62129722499121) (lf 1153055659521900632) (lf 62129722499121) (lf 62129722499121)) (lf 12886237328)) (node (node (lf 167129056133164) (lf 9372026952319524274228) (lf 167129056133164) (lf 167129056133164)) (node (lf 123159866687688) (lf 1130534362850115672) (lf 123159866687688) (lf 123159866687688)) (lf 1693418338862825528) (lf 1144014371850010678))) (node (node (node (lf 1006739467) (lf 963870385479794742) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 101165472088072) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 9076861015148939018260) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 100615582834823) (lf 105565331324982) (lf 100615582834823) (lf 100615582834823)) (node (lf 12027664485213765386246) (lf 1130534358286712852) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 140751984590896) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)) (node (node (lf 3154485291) (lf 1008918478260371500) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 127553751547952) (lf 1728595) (lf 1728595)) (lf 16443662547) (lf 109961363914787)) (node (node (lf 31339638464533) (lf 9372026953419035902006) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827027) (lf 1108015261108060268) (lf 1827027) (lf 1827027)) (lf 141304224719085) (lf 139650862661699)))) (node (node (node (node (lf 1138821) (lf 138553498501187) (lf 1138821) (lf 1138821)) (node (lf 65424767508531) (lf 1144052856703139964) (lf 65424767508531) (lf 65424767508531)) (node (lf 138553499295948) (lf 1044943972181000200) (lf 138553499295948) (lf 138553499295948)) (lf 9445881521099197104318)) (node (node (lf 918828891447050372) (lf 1135019265948090444) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107757) (lf 698136016963354636) (lf 8389107757) (lf 8389107757)) (node (lf 7986798631) (lf 90165322580004) (lf 7986798631) (lf 7986798631)) (lf 3457327)) (node (node (lf 1279072875734794252) (lf 1135017067461705800) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 57730333745161) (lf 1130512369127571492) (lf 57730333745161) (lf 57730333745161)) (node (lf 110621361578709332567834670) (lf 1044943972181082182) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3342703)) (node (node (lf 1062952877763674276) (lf 123156979941422) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 103367511432038939215151126) (lf 108862053679174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523800691) (lf 123156845396003))) (node (node (node (lf 11074117765) (lf 15033630864) (lf 11074117765) (lf 11074117765)) (node (lf 135801968418983) (lf 1008923977966075980) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589668572) (lf 140753058463752) (lf 140752589668572) (lf 140752589668572)) (lf 1157563658807279808)) (node (node (lf 1187982) (lf 810742501127651372) (lf 1187982) (lf 1187982)) (node (lf 12953575607) (lf 1071941932861472780) (lf 12953575607) (lf 12953575607)) (node (lf 16175145191) (lf 1098968476817162276) (lf 16175145191) (lf 16175145191)) (lf 3391803)) (node (node (lf 15369347237) (lf 1144031963297857622) (lf 15369347237) (lf 15369347237)) (node (lf 12249124504285802504266) (lf 140754334023716) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040911023) (lf 1099005860212703312) (lf 16040911023) (lf 16040911023)) (lf 3506557)) (node (node (lf 91277957943849737030778894) (lf 9371846808334429126708) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061472918) (lf 138004279394384) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1144050110474928310) (lf 963869282075697204))) (node (node (node (lf 10134610055) (lf 963865987433283630) (lf 10134610055) (lf 10134610055)) (node (lf 12953526455) (lf 85221546491912) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 9076861010750892507148) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 83572884127876) (lf 963865987970154542) (lf 83572884127876) (lf 83572884127876)) (node (lf 680003) (lf 1098963530759962638) (lf 680003) (lf 680003)) (node (lf 62129722662989) (lf 1071957873766367280) (lf 62129722662989) (lf 62129722662989)) (lf 3490125)) (node (node (lf 8486322024707295297670) (lf 9371756731943835041836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040648847) (lf 1130537658029604902) (lf 16040648847) (lf 16040648847)) (node (lf 13577312604388730732592) (lf 1153051262549065832) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 131951059927107)) (node (node (lf 1466419) (lf 1135012671428460598) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 1130533264412213352) (lf 778333) (lf 778333)) (lf 1024123) (lf 109964048269379))) (node (node (node (lf 7453250302387237781643) (lf 109964048859208) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564851) (lf 10402529288) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 1098960780235505686) (lf 15638241445) (lf 15638241445)) (lf 3178789)) (node (node (lf 819738705199775878) (lf 123157517369398) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14430052551) (lf 1130494776001740822) (lf 14430052551) (lf 14430052551)) (node (lf 139104396091565) (lf 1071986461069115440) (lf 139104396091565) (lf 139104396091565)) (lf 3391835)) (node (node (lf 11745452171) (lf 1080987067414872108) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 130852286480432) (lf 14430134419) (lf 14430134419)) (lf 16309182643) (lf 117657945423939)) (node (node (lf 93091568025198314593337364) (lf 123158725656648) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (lf 9445872513900345131228) (lf 1144024267454660680)))) (node (node (node (node (lf 1204359) (lf 1144046257687216240) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 1135017065582329928) (lf 65424633159703) (lf 65424633159703)) (node (lf 1040479) (lf 140750776483848) (lf 1040479) (lf 1040479)) (lf 141304359002305)) (node (node (lf 1215997189164187654) (lf 131951059927124) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980123837) (lf 1130493675819008012) (lf 16980123837) (lf 16980123837)) (node (lf 15638257863) (lf 1071946878650023972) (lf 15638257863) (lf 15638257863)) (lf 3244337)) (node (node (lf 319523) (lf 123158993764428) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 1130522264732368932) (lf 15638012103) (lf 15638012103)) (node (lf 140203907735787) (lf 140750776565830) (lf 140203907735787) (lf 140203907735787)) (lf 3482023)) (node (node (lf 1433647) (lf 1144037462332391470) (lf 1433647) (lf 1433647)) (node (lf 122610110881991) (lf 1062958374113345606) (lf 122610110881991) (lf 122610110881991)) (lf 7986667575) (lf 1144008874291871788))) (node (node (node (lf 1351813) (lf 783720902826508332) (lf 1351813) (lf 1351813)) (node (lf 7010591510958326464662) (lf 131956428636244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876645) (lf 7305649320498383061004) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 10134659219) (lf 94568201224236) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 140747891376140) (lf 17114325175) (lf 17114325175)) (node (lf 16175145161) (lf 8707908128071660404772) (lf 16175145161) (lf 16175145161)) (lf 3350935)) (node (node (lf 99517413499013) (lf 1135039057694261360) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124504285802504204) (lf 1130512369261789222) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 62129856946281) (lf 1099008059235991632) (lf 62129856946281) (lf 62129856946281)) (lf 3408255)) (node (node (lf 105015105872015) (lf 123157382594612) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973401685) (lf 138004682096720) (lf 5973401685) (lf 5973401685)) (lf 7986815065) (lf 1135006073083625524))) (node (node (node (lf 13355901063) (lf 918833289694380084) (lf 13355901063) (lf 13355901063)) (node (lf 106115288703129) (lf 85222217662472) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990819) (lf 9076861011850404134926) (lf 1990819) (lf 1990819)) (lf 3162391)) (node (node (lf 1237015) (lf 1144009973065302062) (lf 1237015) (lf 1237015)) (node (lf 15369609349) (lf 85222083657748) (lf 15369609349) (lf 15369609349)) (node (lf 68726792233005) (lf 1044943972181000240) (lf 68726792233005) (lf 68726792233005)) (lf 3342673)) (node (node (lf 15637880997) (lf 123158188621868) (lf 15637880997) (lf 15637880997)) (node (lf 130856783528078) (lf 101165472088112) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419347177) (lf 9076870070726705397868) (lf 141303419347177) (lf 141303419347177)) (lf 94568939978796)) (node (node (lf 16308936883) (lf 9371846809433940754486) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 1108013062084804712) (lf 680011) (lf 680011)) (lf 2056435) (lf 117660630409302))) (node (node (node (lf 5167489029) (lf 15033958544) (lf 5167489029) (lf 5167489029)) (node (lf 1466539) (lf 127553751547912) (lf 1466539) (lf 1466539)) (node (lf 2007269) (lf 1062931982679932950) (lf 2007269) (lf 2007269)) (lf 3162407)) (node (node (lf 963870385950048390) (lf 109964048924744) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 14430036103) (lf 85222218137622) (lf 14430036103) (lf 14430036103)) (node (lf 139104127393965) (lf 1108019656671526960) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)) (node (node (lf 26941055131685) (lf 7379517380278345973806) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262711230546) (lf 135250333057072) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8389566517) (lf 138548666662979)) (node (node (lf 134702591025301) (lf 123158994092108) (lf 134702591025301) (lf 134702591025301)) (node (lf 1663131) (lf 140754334629998) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700) (lf 1135019264605519939))))))
set_option maxRecDepth 524288 in
private def p25546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x325c65d860b196a130c2a184910a2d3ad60338eb3805211d4758c32305cd228608f8219114201aa753cca9195e3a646538ea71d5f05746484ea79d4e32a2756c55d19753aae0d281489d33012416985c30b9201ac65d8cb9196e1954329849d0ada1afc37e86cb0d0e3aa46488eab047a3a6463a4eab85a616d4727838b196a12441794ea985a6047c24c814b05e608441c585b49d4f01247504e43995232bc0248cb91c863a5a752c7290c9601aa751c60b0932047c1698e4f0b66116c1c5853b05e6067c3648e9502913a860358e9f8caa3a7635f86cb1c6d3a6e1698e99871e0bba74bc2d3092a0e341794e8b9d161a2274ac6fd0d0d3a4e7278e9188b614ea722c05d1922017c6548499181a0c340208e448013380c383400780ba324402f8ca90932015c62e8001000e00240d281490d121afc36582f307160e3407d823319711126181806a888b11242228e8f834e0522746c50308b616221dbcc0d06060c7c1918ca900920edc65a84911c893a2e35f86cb1c690ede6068049024601ac32a86bf0d96303402482d305de32bc1c68cb9076e15b4744c5c9196d0ede2d8852f08c10ed61da83ef076d3a1e2b6847f08c1001602280e9000a01a2742c21f0d093a0e017802b18813a0624a839105e5091e37e8652848b091413b82468097012c03780128133047404c4685823e1a1273fc2bb1ae11976390865c9cfb0e8c1804e7b8032005407b4685891a01440a5420f81d21a1438a86608417083c137820a9cf3109c17b83ae9cef10842194dc9884610da2c9c42b0a4e18422c6c2c11b9103f61f583e5057e185207dc0fd003e03ea285c32b06b5141e2c984510b19113e285844f0a0d39d62098627086d39ce39a868f8e3e1a3a738c16f036939be24181429cdb01c40484e6b8a1a0d62734c2bd047d399e22f80269ccb1134227853a9afb06d42ec8d7c9cc71afc386412f823a00c40c4812e9cc301c40574ce9884e10022dbc56d0b1d16ce2d984570b6d14fe6738ce90a7e3392702c26b1c0a1cb272fc47b1cbb0d241744e5b8246396625581569caf10446fc4e5585723732729c3e507d20d6221dc41105d110e621d83e508711d1e3a386bd84d61b0435e4e51844a1d04358c7270d61393e251860b0b61393623f82e89c97149c3194e4980e2024a723c12502e6009a722ce351c8738740354e418092388271fc2b9058d38f605380b69c7701240178e209c73192c31dc63b0d8638d271bc4991c6b0b4c1784e3387ea0d6a718c2d300aa0bca717c1db051538b609184a708c138ae08f821f00c622860a5839d9b02192a061c0c3073a0dea433c3091c35218645088670afa2182450c57f0b022282714c0670cf319e4395864c8d3f1c8434f4e27896a05246c087068dbb1bf436e4e258e521a6a70dce0d1c36019a711ce030db1388616982f11c3f019c70ec6c31c371ca4325473b8e761cf43704e198b722f0a70bc315060e29d270ac1710385384e1bf8e118e661b9639386e49c1f11842ef857308013836169811f0cfe1b0c0a5859f05e5382e09481949c130c8c2604e07807a0b9a2b8c5710b11381639e86b48e4b1ccc2e886438c861c92701c7290d85380608e812e8bcf175c2f345e58bae17926ffc0591bf537f624d84c09bf701841ad4df9884610ca04cc1ef08d200cc0984095812a005c04c4df78bba10a42d686149beb0a5c26f85ea8bfb177415d84250c4a1854251829f082617f41edc4c501b90cfe2128df486770cec1ed833e9beb17743128df38576185a6f8cdbd0ce50b4620a85fc81bb176c2fd85fd0ada11e423040d981b2006406e42cf85a209b41674def807a0b8a31fc0130c7e18f26f1c3ad1bc537b616086189bd711d41704de988d204ba6f3c2bf0c2537961d083009bc708f46e94de180ea06e40574ddf895215b411985b49bbb078c1454ddb83b6090230cc5dd0c313766090803f004d2b5623d834505c11c4e394871295a72b5456984009baf120c01f82e49bab1cac33c4dd38ada16d203bc11300ed1bce38a86f29ba3048c0ab4dcf88b6162a6e6c1710391372e1318da69b93177421585390c2d371e09184ad02ad371630d86231421196639086589b870a7c16647118e421c42355c56d0b11192632486aa9b83176c2fe46eb8e7a1baa346c7310d1936fe375873d0e591bc637f86f09b7b190c3774dbb8d4e1c9c33346138bba184a6dcc57f052617a26dbc4c50a0536d635387270e6536ce39d873d0d4536c60b881c49b5f12742604dad889a16c2397c6470e6d1c7625185b08c831cbc26d86410e36155a38cc73b0e7a1c62322c6450e39363e14a8d8e9b5735d43964da98e7e35e46cd4da7853a0b1a6cdc2911b35369613182c69ae3097c6b84da3824a049c1454da182e2066a6cfc32d0801367613881c49b0f175c6c34d9b8bae103c2bf85e88ccb1cc43324d9982660a840ca46a58e621a926cbc3bf1b2b0dc41c14d9386e20e5a6c8c4db031d363e20784db0bd536361bd84009b1707641124d8984b604326c3c40f0bd1361623f82e69b0719dc6c0c7290cfd1c0631d8701089535f66be86069aff06d46bec7430d2f1c7c34b46938e7a1a4a6bdc0bf004d35e6398872e8cdf1cf43374d778e8a19d637f86749aeb1cf439d4d7384ba35c614d82c68cd70a840cb46478c8e19aa6b7c4d1050a10026b6c32f06b1) (q (ReplayFast.packedGroup 6 0x1a1c7508493196a3ab4306c49f0c19019615d86230599001e658800f0ede30347228c91195212640328e9f192e015c62e80411d4219fc394864b00ce3acc0038cae9d57130c6594ea1823e3aaa74bc56d0b5d01966548c0d0ede010474f810301e203bc0808caf18c600b403286550d7e1b2c74b83b7197232d475d85b29d3f32a47228c9109323034169804118ea3a7c657838f05e61b0e36187290c9601aa722c15d0edf329c6548041181a3a843b78caf1daa32447678c751c8a32ba767c38f1d9d3b5602e8ed48edf01043b7805d19223a7e7598e9e8edf3acc653804118ea3b5c6488c751d66010400a801f00ca035c3b74edb88e23b6626285590a091dbe169864d0e5618f4191876e85df0b4c177476f98c602f402c8c5d00821dbc009814f013a2342750cca900823b6402e8c911d423032767c2d31d9d3b6676c8ca89daf01a41ce8ed69db33b640864ecf89323b3c76b4ed98082329c63a8c0d1d6601a432986fd0d0e3b5c76a8c909daf08647574ed598ea016408c8c5c801f003c6064ed3857635ca74ec0551d5e3a743444ed1830e32ca767ce9505e53b361fb83f1075d3b2e2de8cb683a705240e98e259c4a19fa764cead19693b1e394865e9d8b0fdc1d74e1b8072386a761c3a5046603ea74fce9f00d13b06195835e9d7f07fc06c4ebd871616ca75ac0bd01d139f624f83211cf93aa623a80391d4f0c7c1734ea388b2009a74cc2d3043e3a047578e959d2a1b22721c47100720c7c70dc34905c937961a383430801183623a8ea28a2b12741908de4876f124471a400f99620edc00744cf882637e2235c51b196511260248e348883012474b43b7876e146c2318441093e3a8a221c43d1c81110665483b70092118c220806700523a0c1a4844905c9110621e8e38876f118c221843d196611ac65b83b7093e0c7c1808441195e145465c84cf008e386c64844cf899e194c37e86871c3618346484e1b82ba170c6534515893e0c7c1808427098232cc58d8b190ada0eb41d38c75008a133c32a86530d7e1bf438b86870e0632440a582110b62145464b47038ada048c743832f0a421004753856488830e2c18f8eb907460e841738deb18c631d465c80390656011475a80bd0696192c20a84110e52141c1ea865f04c203a410e8ca6876f10f46548049076e128424e8c911972390c7598e1a876f0124659846b196e118c3818caf00d6195435f86cb1d2e32e42b68441087a195432986bf0dfa1b2c34382f31d520e2c1c783b719211c0e1918eb905ce318c01c8115188117ce3958703089511160ff858e8023008c04b400f9962003c2f9801119721114653815d1922047c0238497099e194c37e86870c19111674c8caf002201b62e18cb880d701ac000806c8023127c23880111922011c26786550ca61afc37e87170d0e0c7c260853d0ab232d464b8493088a069c28c4ea3863e1302008c0111d3232bc23885c91976363465b4e99893e0c842388e988be732c42f9800e9d33146c2604e0d80f202e22f9cca900923834653815d1922047c24c8e991d5e05241088ea51d66390c24e8cbb0abe3a8c2f94ea58932390274cc0491d4a19fa706c0491d3232bc75980670caa1afc3658e0d1d3232bc25084710a3638226c6c56d0bde162228dc55f19750ede2da823d18e9003e65883b7001e3244023851b099d02ee05d81a71969146e32986fd0d0e0c7c24f851a8c1b052405d85f3996a069c64b451b808e047c23a84c1192e32ec2ae8cb509263a3a28ac53d0c02149c65a84c3034e146a267c067075700a418f823b88ea0b9a05dc35718ba069464b400f8022048c65980bb001e371a11bc0a9016d003e659800f195e127c58d85c30b9232ec65c8cb708e615b4727846102f20cbc268420186ae02da05dc211001e32bc091849f0b86172465d8cb9196e08f411b823b08e615b463a8461008a01ac32587290cbe02ec28a80e8817715b458d8b19017602f46318ea70c1a0e9c1d58401099e0a2c10085f30b1518362b685af0c1a0cbc6c64ea78be2162228ac49f07160c7c180400f893e0c8418083a3074231d465c80451d6a193432a86530c961cac35f86fd0e521c0c38b86870cbe003c6488495823e125c10f814a801f127c1908301074232e41d18c75001e0874008400f893e0c8418083a119720e8c63a838b001e00460ae8ca6801f01142de80e9196e32ec008800f08e6130429e855d196a130c24785150b2e112a1dbccb3196232a47538cb100923acc03386530dfa1a1c1db82111d5e324425086550d7e1b2c169849518ea3a0465c8ebd092232d465d860b0aba0534169853b08b60bbc1c585ae9d7b32c47598e409d7300f4758449580923acc03386530dfa1a1c1db82111d5e324432a86bf0e2e3adc65c84951c813abe08f849902950ede0248eb300ce195435f87170d960b4c1db8c751d0232e475c8e0c876f194c37e86a10caa1afc38b864d0e561c0c3258729076e329c74f8eae9c1b38dc64843b79d7a32e424a8e0d0b7a324465b84730942048c64b8157033e074c29e83b709813af6169849d1d6e0e9464885b30b6a047c24c856b0896130c65a8ebb8c1632ea75cc4a102460b4c0ab819f192e32ec75c8491196a182c2d9838b05dd3ae616982f3071616cc300860b196a130c2a185169d6f1284091823d074a055c2d9819f0c02) (ReplayFast.packedGroup 6 0x1952364c6fd0d911b5638f86d48d9f1c9c36746a78e4e1a9a35cc7310d7118e639886388da31cc436846f58e7a1bd2356c73d0d591b6e39086da8caf1cac32b40138e52004a225c70508950f8e37c83e28deb1bd41f146bb8df60f8a35cc6f707c509ae35c826a8d6f1aec13546398d6e09aa009c639002532be2f784791d1932a622d8502876f013c1db4ca780aa3aba220c30d0881325e0908e6e825f11b409745938bba164a648c0551c6d0b462ed82d098eb0ae46d34c638bba37ca62ec0591bc1031e08880c68af3177c2bc417b824a05ea308c5dd0c2118562ee86148c2f177430b41438242050a268c5e109a117ee2ed85fa8bf3176c2fc45f78bb617da0f2c12703c917fe2ed85fe98830a646c3442f885610ba0abc4a902ad303615f8df68a3301846e3443f84fe09e412043ad887e14620cec3ad1bbd06660cc827103392c6e1f4835e963314ac2b1409f80de027a56ac0a901691dbe26285008e2f0f9438ac3e906b51c3e23d8e1a8d131afc344422b84560a2a386c32b06950f5625183d48e07047c0d385471c4d1bbe2458e8a8013002425a46c58c7e1b12371c32b06b11b0e39886e28cbf0b4c32f4661895608c46e9465b9d2216ba0a5c11f0295145e2458e3887ab182c2d742f180ba048c11e8e58800f001c64b40bb88f23632006c48b1c69001e32d8c0d001a0bc400384af02ca001c18b806b000e19841c580bb1952018400383170caa1afc1ea8dc7033e1c5c38684ad000e171465b8cbb0ada393c2d88cb50c02121c2a38517087e12d21eac3d5000d02ee003831705a6122c02480bb05e50f56118866085e3196c1788007181a0034257816500c2001c18b806b0caa1afc1ea86618b7e32e21eac71707a902ae055802685e330340068ca90092001c24582d3062e0bc232fc38f05e5196e003800d0b96329a329c11f1d1d17c61c983e30dde1c9c37c451d891a3a82006c00d195d11162b683ab88fe1112006c007095e05ac0b2800d18ea040c11783ab074603ea1d5cc0d19520124003830f09160b4c178c0bb05e10036006831d07550f560918007046239642d9819f0a72180465a84870a8e14721d5c00d060630340228007095e05ac0b28ca905a6122c05d8e8105e632e41c584ab046216d46e985b308a215cc65b846707aa001c24582d301760bcc1c58b1b1632041401e83d105d2109421d840106860d047418cb300d21534007c6551cc612d2006cc0d000e12bc0b58165001a08441d58ca900c212b46e38301084e067c1cc800f18c600b42f8463d9cc619522f8c007074232e42448399084e011458d8b1900c6195435f8717023231741a78357080232d456a85471d561462007cb1b1632041400745718b3a2462217c5391bd90eae022800705a6122c18780bb1d020bcc65c838b0956374c2d98cb708ce0eac1eacc63005a01a432a86bf19761c3430584b50a8e32d21d5c10507a502ee003830f0d85012e2a684b4801b01140258c63005a02f40068ca900c212b4180838b01d2198438a865100c50036003830f001a098c036c25b13a1012e082800d19520184256810516362c6418084270732003e6f783d508220d82006c007061e23c412b88fe800f30340068047023e32c4007849f000e0c0c0258c7502ae0eac65c8497192e02ec761404b9962003c003800d192e11d4023811f06060eac7038c63017a02ec031864d0ca61cac37e863d0d0e05242238493196a0d5c62e804b00d902ee00680bb001d0d5602f8e7c837f0d1c17241b986aa10020abc05f075a0c02006ccb119220574006816080db3aa4620400d994e30340068caf00da32bc0078cb1000e0c0c58c8b1b093e018418084270c1a0e9c744847502461c0c74384e71bd5003664b8cb1001e0184653851519721dbc00383031962003c24f84c1194e018473e8c75008a145465c821d07560c041c5815718ba018c32587290cb6197c074800d013e06a47644157800e0c0c658800f093e329c0308e7d0a2a32e41808399084e2c6c58c834f06ae1004765812316362c643878157037e06e46f68cbb085e17c428385710c660a6c145470f997610bc2f8857104860adc15f8632801f003c0038cb1060611d400a82e688d71cac3874361865610021aec35d07e20d82007cca9000e003c759846b195d3ade04f87290cb53ace64b8cb1181a01247598eb7090a128424d8c91196a047c0d38ec3829219fe33f87290c96018a107c049017a083a75bcc97181a32c4003830308ea05746488499023e130475980491d6d3aee71281d09d73040c761420f843e0e441078eae9d6f018c32986fd0d0e05240d38ec883a7047c0e9400f801e32a2756c4751d713a7e01c82e69c8b188435ac425086d003e0b086b5195e003c0248c0c8d6b001c235c30d1819003e64b8cb1194e003c2358cb90d6a1dbe2398eca8d6b32c400383030942303475984c105ce00e462080630ca61bf4350853d1976157c659818703a9146e39e86b504d511ae65884a1000e0c0c1d2823d0b6a11442608c0d1d66018c32a86bf0e2e3adc235400f992e32c42508123000e0c0c6068eb308ea382429e80630ca6192c37e87290d42197c1738eb900723104007821102ae067c28d8ed103a1003e63a8c63017a001c18180e90716041c1e940079962003c003805b18ba30340308c910082325c03586530dfa))) (q (ReplayFast.packedGroup 6 0x34347768c3908ea010c01781bb03de3ba4637864b1d5a00f47018d4d05ce0c0c18f8e9b1a5901ce1a78d55000a30e462f8cf90006129c021805d02ba34340398dd102b6067c661802f00c6193c34f81bb03ce07bc63780bf039e060c6af41bb987200bc02180630c9a37547738d6108e6192c7018131087a130461c8043037501ce1a78d55000a317c00184a700e63bb461c8043005e018c326864b1baa380c098843d08c613040ddc31f06063bc2039c235047230e467c834f1aaa0574686800518be000c253804317e62fbc196828b0376056c661802f03e2018c6b0864d0c963b5c6ea8e03060601cc21e8e35063e34b2039cc39005e000c2668e011d9205f40398c56865b09c40f380eb069e35540ae8d0d00ba048c23a815b198607bc637803d0dbe009c19682e89abf315c36fc03501b515be3768392869f000c2b78d2d00c2357c0028c3918be33e40218bf317de3a3c1a78d4d063a1cf4445834d073e02cc1a3c3470db300e4171434f9abe30e436c80671d1e193c36d864d1baa172c2e28d0d1ac205646618f0718ae350401c847f069d1b6661c8029005e330c0ac84831ded15be67c8c5f1d1e15ba002cc3918be010c29e8d65000a34b42b7cc3900863c04661848b061e3c141998e071a8100167408c57007200142b78d4d063a0b8a2b7c0051d02315c01c85c51c9a3582002ce8118ae357c1998343068e350400282d9063a35340018bf317de0d4c29084011c5a15bc73e400580c214f40018c3917e62fbc39e83530a560e2c1b384010a321b6436f83a904223b1c32a800519093a066af853d19f230e401580671d02193c19986db06ce3502740cc390056019c3268dd51e0e330c0ac8dd71a1a0c747404f0788d23b22782c483007e0ba2781c2b71ae135960018d550aba3592780c48b061e00bc234800e9dff13340bd4e9988d2121c2a38e991d913bf6015804300cd3bee1d1831d0e793be601580669def343477ac5cb1a9a3bce18e82e69de338d46964eef8056121c2a2800f801e019a768c483007e0b9a6afceb718710e7e1cf83990801000e0018d551872357c75bc3151a8139be3858e3b848e01aa6afcd411abe000c6aa8545187201ac32786db06d50d3e1b3833305d1002624380088007000c6968ed11abe000c6968cf9069e32d4666434f9abe000c69684911872056c71d8cc2800733e46af8c391a8215240018045190a0d546a683131d6e01aa001ccf91abe000c6a0854900b6127c61c834f18de00b4031864b0c9e3604763869f0ca6333477783031cde0c4c1c58d4d06aa11d464280bd01d208441738dd1007200fc0cf8c571986060c0e84eef9abe33e461c834f18de00b40318d410a923ada776c15b19853bae0ae8d0c9d6f193c36d8d41063e0d9c1998dea869f350461c8ea9069e00a40178cc308ee3a9a754cc3906263ab46a6434f99f2357c6a085491872019c32786db007a0d9c19984751da906e61a781b88ca7124c32940038006317a1dbc6db0c9d000e61c8cf91abe0edc001802d18de3ab46a68ea90c9601ac1898d409d5330e40d480431d6d0ede61c8d5f00863ba43258e03076e3aa469643b79da20eda773c1f11dcd3b5e23984c09d533b5c7548c569daf30e467c8d5f0352010c015806f1dae3ba60318c389dcf11bc0984ee583b6090a771c355021d3b862498047035e3b7e0338edd873a052276bceb70c953b5618f82e49c431244024802b1c413b4661c83091a813b3e2a8830709693b2e15b8d729d9300c40c18e009d8737a46b24eb380a208640a54eaf87ca0eca755c0ed018d3a666ea870909693a5e02a84990ca538262a88e0909693a5629e84c09bd3126c6f44e8f8aa23502746c29d058e09e40cd4e8b8e8e180a744c4271d813a062e58d4c9cfb17146b04e6f86060c543988d54996b126402a81a7196937b624583071c6a1b1c70186db0e0e37b232fc1c1094e3742029c0530cbd398e12c82c69cb30ccc2804e39856e0b220bcc17908c10fbe1f783f706bd381e7038e349c6f0fd41ff835a9c571154280407380e605ea713c2bb0599388e6488e2306c90f562b983d49c37038c31f40099c6a15140044e098e0e380c6484e079c460d9a6fbcd81029537b61b384b5066637b26fac47505c937ce1f884369bdb118c1724de98aba13026f0c49d1d2d377e43980e71149371e09180269b8b0fc421946c58d8a38d26dcc47b0e190cb619680768a3b2c5458b8400809b013428e4d91891a05226c7c4a506013636711836a9b0f3a546534cb7809e32da65accb5192132fe2a8854f197d35be1f783f706b532ee31682ce9973104421b4cb7992212640d28cb58d961a240a44cb39bf2108c58d4cb18846142a433c47109811cf625683008e63127c180409d813a18fa38acdf908461c52395c49710cd1ca60228e2a8e071234381404b88ca012a32dc4a30cb51c9e2f08d6e8e430a5c6c8471f80861472382c0471d411bfe02a8e988dfb04746f446fb8bae37d22fec5fd067d1be623a8e088def18846e245ed8bae17b2096c11d025904ae08e812a826304740984147823e051a179c2d305e5052608f81488c07176430146098bb21822302c5d90c091b9e2eb8d8e8d83175c6dc45e98bae17a217ac2d305e917ae2eb85ea8c0f1764303466d8d8219b235dc6ff0d751b5e37f86e68d7f1bfc36b46558d7e) (q (ReplayFast.packedGroup 6 0x5140b44f2582663c9c2f781968b9f0a7442e8f21058e0adc4ec841f056a167430287410c861ac413b8e230ba6173c1dd857b1e4e3c944d84e9389463a4a793c133040d3c960ec82251e47037c0864f2184c6388a78fc29d1ac93c6e7118ccd10ba3c7c42e8e231e36096412f89d91e3a28aa78fc62914513c6e5158f1b053a0b1c15b89d91e3b107c6a6873f1af2366c4d84f1b853a0b1c15b89d91456107c6a6873f1af2286c14e82c704f215f420385e509a63c66099819690bb388c6668e2304c6217278bca2f13b626cc6d48d4c90bb18b4315841f053a217451782c7056e276c6a6873f1af231042be8a1c90bb31d420f82b510ba181c30285110b2a166c2ce8423131a25fc78ac0f307923c4e1d98e8d87ce37e242ec7450cea18ac20f82b5053a217444682c7056e2774746811b1e17026c05b4e8d81be039c51283c90219217639f8d7910ba0a6420785eb09a63a326e2cdc5069526b6064820a90bb01e439f8d790cca0a7416382771e1e26b404682991882366c20781170af63c2c42e4f11879237e2787c40b09b23c3614c85ea935b35e43328c411b360a6420781170af626b4785c0c904113bd61318c749ddb016401349af8afa15fc4d74e2392263bd448a829d1d36246415a841f105e3bb414e82cd056e23c41678e9b084610e421b83bb0826244471189169e1306841114eed853a3a6c48c8eed0c56245c303873f1af23c246204eed8a1a144477688d09e1315f44884ef5853a244c31684391dea245c2098ef789ee370277ac29d0c5a0b3415b88f1077632ec0328919083e2444711c24b0ae315f448c85711c463532778c4070d813bb60548e549dd718b46e44ee989b61b9c739818c9dc71a5c0d94ec3853e359275bc2930b06033c0fb86a90d4e191c39981170bda01e4269819a9d6715fc0678c709d531cfc6bc86c09d4f083413f81969d4301e40cc4e9b857618941664e8f880e15f42f44e818afa310273ecdab0bd1388e2e886430e81381e6d58d4c9af71b941bf4d6585720b326b0c2b90391357e1b883929aab16843024d4d855e35062ce86049a5b076428d4d0d851e10140408cf9819e045a666c263059d330e6d586048de31bc43a24c858d7e1cda637c19502ea140262bc2b50236181406f8c398b2a090a382c14d038508e615b8259059506ee0218062800b015c6bd400384721c1461c8003005200bc661847705cd000e62b8003000a0d5c6968c391a820c240dd806698af000c002823906ae34b461c8d41061206ec382864d0c9637547018c911c6a333421e815b02ba33e46618d0d1d9200bc773813118ae35840f78c6f006a361211cc1bb0e0a001461c8303063e0c8c6968d4d047219343258dd51c06324471a82ef199a10f41c7812300b2056c0ae8c8519f2330c6868ec9005e04c462b81ef00e200e46bd8c6e84730c0c11c4c5f80ae02fc6ec4bf38dc20e1a5f8ce291d9106ee0018005037630e2382c005000630e438281bb809206ea382c005000606ec6aa848b18720c3c71a8c391aaa0c3c36586550471133677f828a86a7016432f41cf88d200bc326864b1baa360437e81311b220a3c0b781ce865b00bc7148f06839f12340238d910296076415581bf836a1a5c35b41bb86ae34b20d6c0370171026622d858e800b02640028ccd1872317c0218bf1037606fc6a68ead1aaa0cb4661802f039e11a4017848d008619343258dd51b021bf4098871f1b22052c0ec828f035606b41a7c51b0d16063a196c005199a026401e81bf1a9a120c7828ef305ce0ccc69683031c4635020dfc099065a35546a08ea9037d0cb661c8317037f06fc11cc06b187106fe0028ccd1872317c3258d81037e355438f8cf8837f192c7018099007a001466684751a823aa46488ea71a5906ee04c803d037635540df8d851ac208e42e28d4c847306ec6aa8099007a06fc6c28d6108ce30e462f802b00860b9c2418cc3047219340e74239987200ac6ea8ee7026234340f3810501b106fe1818005199a30e462f81bb1aaa123477e864b1b021c1467c41bb987200ac04c8005199a3ab46a681bb1a5a12641868e408377026423a803d1d4d02660028ccd1872317c021800317e62fbc637802d0376343404c8063013a321411c8499091a34b46aa805f08ea0c7c6c78353069a0ea420080b3007206fa11ccc5f1872010c0028ccd18de00b4196409998de30e40028ccd005a317c02180630c96360411c8c5f1872010c0028ccd18de00b40dd8d0d1a82018c04e8c85093212346968d5506aa35341898098813b192c6c0864d023e3acc10c80bd088e02740a340998132355461c8c6f005a001466681bb18be010c031864b1c063244696831f105e3b8c6868ccd190a091410c886a813330e4637802d000a33340dd8d0d18be010c6a080630c96380c3268dd5062a02646488cc31a5a120c01f8ef4865b018c3258d8104733a8467c423583de04aa0ddcc6f0376355467c8005199a30e40168c5f008601343438247039f3adc03341bb987200b462f804300c600146668c3902be330c0168c5f0086192c6c08cf91d4201cc24c8d611a5a11cc001831f1d8500161a78d55000a3baa039c46f03e6018c33c8130800b01cc1a78d55000a317c00184a7039e330c0dd81e703de036463741cf869e056c6aa4073869e35540028c5f0006129c0398c8502ba) (ReplayFast.packedGroup 6 0x26bc15a841f0c0a246408d859b0a1a144404d81c9131a03cc6a6897e935f037c05b809b135e046c15880a9132526be02b87f7083a289c1e480ed0146043c01380350171246615a841f0c0d08864da8a33056a107c48c81cd13223da4303873f0e821d1436186b10cea26bc06f811b0136070c382814513ba09340ec8220935f043408383bb0792032450f8a25081216046ca4919922a26447b4841f056a181c39f87450cca19d405c80b700f2026c08d80df020e032450f8409022d245620f82b502de144430387430d2e3c2c0da41f9922a2594131829b13620a7c146853d1456175c26d86e7081e15fc39687330e6a1cdc353868f0c8e0b3c31781f9049a27647b3898f056207340b7818d03d2146a0fcc28d0a7a07e40678a1a83f3045c0fc8129030605ac0b08cd50942219a48ac965122a137426d84d3143228ac20a85ff06560d2c0458d84922b098c71f8295131e24544878a2c922b05bc0e682b1083e1444303873f0e861a3434b8f2d036a244603c809b0161243e15d82c691e30aec30f82ca91c7098c71f48d1857235c2336c2951a1a160c33687391e45026631585fb1b8211e404c8504917718ac6e0482f88ae3a423a3c40b0bd50d3e0b7834e8e5f17642ce81d90e8e18122b9c57306f515c62b880cd105e244c39782b5083e22ec7ac89170dce1cb46ba86070a2208dc468472f922615c4066872e8ee30a6c165472f91761dc448c85fd0c4a245c26d86e70e6a1cdc34786471b920a54208890f122202046868f2d11c6234414d8d648ae3033448989150ae222ec3b88919052a17f47b680651c8a245c487829b0806137c47189af122217b43978d0c8ae3107c30089130c5a10e465d83bb04963bac2098eb304a223c448b857112213ace47180d90a0e245c75989109dd73bac48947258e4a310235ac6250d69173e15b85ce9ee3146c345818c936f10ac63146b7855a09ac35b86b10d2e26da34cc6750d313dbe2088dc883db07b408b4db59b6a07d27b6c4111c89180e28886029ed705340e24f698a1a02a40e44f6784e209b4137814d038a182c1204f6583b209340fa4f638e6a1a3c7964f618c5637227afc629059d3d7612f82ce9eb714443a386069eb318ac7aac4131b913d4e2698f2c9e770a7c30f8e269e5b05bc0e6818e9e47137c20585ec8df7102c37d4f2184b605820bfc26902fe07d2789c261021d17461df857d0ba1398e1b883bf072d27e63138dc890ef109430c43318dca0e0a03bc33100ed21760aa8e6889d313cc27484608fab106c42e47d3856e398a39dc25d059d1c8e05481c28b9f095c163436f83b209346d243298266077410240cd8b9e3c8406688fe81cb0dc41df859b07061cec30240cd93ee21dc1b78f2313f6104c06680e3884a187421b40cd9e2627e479189fb0faa1c8c3708413054a27cc20483c913ea0dc420e83bb13fa176415a859b0c0a1cfc3a086b91b7a364c1cb839313a2037c07180e505d6033421683290bfe15ec362c383096303240834329864e13b41ad83590152196c29d84a70489033615284090fa61f5c6e085fb09fe15ec4f883830b9a0ca406684b10d891f561e489f5083a1f546ba86eb1b26274479689fd056a2172796c413054a109430e82bf1b82185430b84ed1e593c8e4f98409079227d41b883bb0afa3a0439687330dd61b946c9838313a2032406789a505423d4a789c9f308120f244fa8e2313f60a642be8cc313fa1884789872d0bda134c29385649e27188421286eb1b26274415f85270c2d330e20e82b50b36330c7404e23854a388a1b7c87713ee3cec1b789f91e6610e44fe8627056a107c4fd8299081e17a43968d750c0a35342ca859b13a227d407984211e250dbe79d84cf13f60a6420785e90e661b941b789f3021e03241c34987882210ca1b7cf3b099e27ec14c840f0bd21cb4337836f07ba3d544fa853d087218c47ab898705623d6404d8f2302353d6621c84210faa32cc38a860b05fe0ecc07680b51e9f02247a74f5782e202a429c82c103913d561b889f29ea7076c09982049ea314443034f4f810a009a03bc0a300ed3d3609981609e970fc41a54f49887210cc21286309e5716547954f4788f60b9a7a2c1f71e8719243744e0b82da382a7a0c1d91e7f160c6d24f3d883e3532642cc85066d3cd604680b89e43173c79088ff13e6160479a4f3b9e6e37e279cc57d13e53cde20989f30afa27ea790c5cf11fe3c8479ac26113493cce31084389b270eec1e489f513e61074073859f1b253cc6212861d08693c862e789f30812173c79081d9019e092c148887703ee1aa43238f2f9c1a045a6d2c2931b4919ce156841d01ce167c08d82250d6219ca711c4131c45350620f8d409e5b128c06e4f2b81e60eca794c52b03893c862e7806d11fd3c6e05281c29d6f19b43744e238c4e3bda42ec59b0c09173e14e8e2310ba173a4dbc221023206c22e7c5cf1c463c6c5198a2d1e4209644ef82ad04be26dc12c89df03b2092c20782990bae0a746cd872d0a3605b475b4f21853a0b1c65d827704f20adc4ef8f211e4e04cc0b5816109423b5a790c40f136e07641268eb79d6e288278dca2d0c5633326d2c1f70d4e1ccc2f4485d857636922e7c29d1e42217478d82c7056e09e413b853d0c020b3c317841f056a27642ce86050e821ac479289b1049a07642e78223095e)))) (q (q (ReplayFast.packedGroup 6 0x123e51184e3091e298c1398285033613c44fd854313e200a42898dd10e22193c393c69f03a91c4603589f100520ffc1fa83ed07f60c0c0318049008a1474578873d01e60d2c00383351179169e19a80068a27121425684a1162a2c840248465061e003a271c46d091e13c451189fb0a86130c4f8812f0cf61c44271833514ee123c2788a2313f6130c4f8854308da04bc33d871109c60cd434f867d03a2069c5a089f109e200a400d8273050a066c1ff83f5007a0d6428c85130b4e0c0c18f8e991769169e123873d118a03cc2b5c063008a2bfa289c4ad15c60fb41fa83ff07f61c9c139827b0502158c0ae8475097e1cc45c4820508c207bc2d389af116d123e1398285033613c451189fb13e20fb41fa83ff07f61c9c0148a9d14ae11b470086771b02123c55080470ca5123e2618543153a11b40148e011baa1c2433b8ec7143e2abc250815d1ba22a9454e811d003609cc140803d08ea2a64102846103de15ac3c489450e02123c2898abd0b4a255a50fc487096a0c0c1878317154e2ab401e8efb0e7a146454c8a9b071608440228eb4943b06a40e849fb956e00f408a8aec93e7069c249804703a238940a444f18222044c6ec84f104e60a140cd811104f6044c4fd8a1d13e6371c0e249f393e2044408989f3143e28945f381a71b8e2d32512c9f30f2604440898335177a069c6e38b40943f27cc0888113156e069c6e38aa093e3287c4f88ab2943f060c0c38b249437286c0d481a516a1286e1ff83f507da0fec56181a715a527ee139828503360ffc1f68b7313f62a8a278c273050a066c1ff83ed09e22dcc5518a2313f70d2c58881890f260cd45b344f18222044c6ec81110226009c27889fb08a60ffc1fa8a1b06b513c650f8273050a066c4fd83ff07da0d2c1ab8111022613c40c38793066a37645a08b97004e001c24c805508a604bc17286770c770c0c31d44f18222044c555854f14462a740c2802708be114c22c845d0f3613c41724a238222044c6ec4a21873a019a3c9c11102261e4c0134a1f93f604440898b4d004e04842298a1b173e12645598121164a00c42298a1d05ca0c0c7208a82943b0ffc1f6834a94370ffc1f689fd06960b924fec31f02c927ee08881131b8d27d62458e4093e704440898785004d27c60c28a9c93a305344d2c25b02d113c625f81650242009c09e846089cf139c278846089971784265840092bb13bc27284608d8b16142c3846083f3029c17f835c80db07e403688fe8bd30e7c1ad41cb873a052a036c1f900da27da0e3c4791b9e140a0a7c14f02c103360e58279038d01b60fc80cd00da257414a86c50806104420989f113f627cc26f85e907760f244fa83711e6e384c2f645e992ba1b14201841113e2104c4fd8081052a17a439b8647022e032408746c5943627ec6fc80e313fa0ad478889f5083a0eec4f9840906e2166c302873f0e821b0c6de8d93072e274406f86c513e615ec2c089a50546076c10482070bfe034c23e82e694373c444fa895d081e17a439986e51bf20eec4f983710afa0dfa2f4c40f052a3ce42f44a198c4227e6294886a93bb16b44d749db81be026c08d49d9829a10fc0e249b581e204324d9c477028526c62cd8e6290d70b0430b46e988423c52036c26100d919266bc8e8080db07e4066806d10d5038e20980e280db26944ae84131e2227d44f9828f049610240678581077e0dc41c186e90c9207dc0ec806c931f104c4fc486b84b607e412589a513f627442bf840f03b2369406789f28ae3104473b41f9819a15c40fc886a92d30aec312894c92cb18b421c48bb882622ea435c26310d6259c65d8964911f0d4c05b486b84c621ac44789691ebe0b3c311898f053626c24c7c2630fa60b1c1548295145a276420f859d1456181439f8d791d1e286a4b4ca29111f098c65d89b304c60a6c50e888f199a107c765862b13b628bc7038e8090d7098c0f3886b199a18b4312862b146228bc20f8f171b360adc3e9888b0e5a09bc3378d75016e026c62b49598b0607da447c90f146122261bb80c690d7079c1318a291ebe0b3c5158623145a0ad420f886b04de09b478e8d9b13b21cb46ba86050b2a166c12180f3144521ae14788e30fa6263c4ec816f0e5d07e60fc886b1111223621382ff0a1521ae2b8895903f2223c2b881f9019a211c435888d04b2107c15a86e70e5a35d448c86050a2216542cd8855110e03cc0a68244911b22344a3c29f0c5608e2435c1f910d6107c06681f9108e251c70386e6928f07e44a384131119251e0fc8f6111190886201843283f315c406681f90442251c4b589598c4a33324a6c29b04be0b2a4a3cf5912d225344a3851112321cfc6bc8e8112c5253620f8f5912d20ae4468894d0afe098c71f827118821cb46ba89191a9a14347b58958844308846664993839a05bc26e89918102063a110c22103f2189431589930e7e35e44c88a33052e3a3c51049918c561cfc6bc86e711c6264448ac1cd12290cc61988732932707e431586250442098c71f89dd09b608841318e3f03f218943e9862b13ba26d44c9816f039a0a5c37387350d1e38340c749dd946626344c849b5883e24646a6851112fd26362888918844307e4136828d04e20a7c14d8263059e18944c68220935f03cc121498d8dce103c39687370cde35d4323898d020e0324797498d81be) (q (ReplayFast.packedGroup 6 0xeb4700439d80ce0e7432940cb81962a8402981110226376433e84890cf62ada065c0530cb2127c00584710222044c01580cb060637642828b41161a0c4c0c18b451d5a0d5456d8af5008a27cc039864d16aa375476b812b05c2079c27a85068a0b032c32c867d0056011c2828bbd06262f3428a835500c62fe4583864b092e087c6fb467d8cb2197c0054505850a044c1ff83f504f614340e2850506bd19ee023867f0ca5032e0298659093e002c142811104e6044c6ec831f032a197c06580470cf5032e08981111bb211c4065867b96822d4458685490306259c2af8b5a819700ac033864f0db6192c6c0864d1baa044c0888dd9023e194c594818302561e443c78027007a2bb426080cb0a7a18fc03e83671779197e2ac860c8cb304440898dd902c90356088803b03f6041406a456b84e609ec163449189223902244c02f00562a720ddc0491c3e110205dc00b091202ec18180530222044c23d8dd90376295c5318a77030600c478383070cf629cc32c835714b61c4419982e08377044c08880bb1bb212240298315061e2aac741800703762e5a244c1110226376405d80530226122452b8a8714c6151c0c18f070cf61a7c50e81d114b6067c282c0b9015d122618b8315061e2ec45558e83177a001c5cb854703063c1c33d867d0d3e091c0e881a716823bec2b544878c9a018a05dc0530a0a02ec2448aad1556154424344898222044c6ec80530a0a12240298505135e197c05d87891639197e25783ff07ea0fb41fd851d065a3a640238043008a2e8c59e8ac915fa197c117816a8f130c74036407b80f6004a278c45b0a1112263c48f06890f25b45118a9d08d201ac123870b096a121c244831d156e13c41d08d8e92db04440898dd912d926be01589f492db2a74553870380923c02364c3ff07ea0d622dbc0550e05141652b805300160a140888273022637640ca8a6303063a6454384c50a0a156c549450588f60444089850514ee15444b3879b05b6009a05dc05300160a140888273022602ec52b847b1bb206545318e99150e13142e28a8b152617bc2ad85028177014c00581110226172c2e285bf1bb213c405d8ab9171e2cb41968e99008e010c5fa8b5515ae08c432f44f1957a2cc41968e990092010c5fc8ba906ae2b6205dc1130222376405d8abf166a0cb474c804708f215b405d8bfd16b6123e2628e2c85bb0bdc036405385ba014c5b7800b0b7e2dfc2e286c885bb014c5b782dd14d60c545b342dd80a62dbc16e896d091e00a45b5800b14d613c42db806692db11a401f8b108b6f19346ea896d16fe00a401f803d16222b7c09881e703e616dc5bd496d848e1c2c24484b50a7a16e45bd8b830bde0a141398caf0a0e04fc0ca46c996f602ec5c144f182220124023804516c62ce457c83a301fe08f41178b7f0b822d7a247c47b00150bd608881131ccd0b7602981130222009c07cc12102460592029c111022603e4029802681070124034405380a62dac07c800b08e23ac2029caa302422c44018812301f20b740058083060627f45b18a6b0092014c3258066810711c4041405382462ce402a849902223604701805305e62be41c580ff0422329a16ec11102263a8a107c4550a1103e6005847115460a14139803f007a065416e832301f2020e04184c081f32b7c53584850942127c24e8b3916c62dfc023820f15f203e41c58161020639ec1088ca70d0e1b2417a40f9822209ec14080f901fe040c12042dd85ba29ac238830305b60c7c5b18e211db22dda16eca6b16d62d9c097c31300d9020e2af8b82801713c416e8b731546123c01f8b11031229ac014812f0cf619f432c824712da2dbc5b38335062a020c005806692db0c8c1ff83ed069637aa247ca6b16d6123c1898b668caf19e4031448f94d600fc5888789025d0b7624784f1156600a401f89f1164a2a0c16e896d135e2f244f98b050cae2f540358063061e011c5cf8efb1699195e01489f3160a0d5432b8b9e93e7011403149af80d60c4c5dc496d8c9a3754700846307fe0fb41a582e085bb2a0c01f8b2500520b744ab864d0c9637547018e0102563c1c23781e717aa2fac18f8323173e2f24220858f0ada2fba4abc30300d51c9e139828112da033c45e894f04c20812388c06f0105123e13982850336123c52b818707fe0fb41a58a7709c70cd4388448f8222044c6ec848f1556153c278802913e22a7423684e30b4f1c9c33d44e393e2380454e400f80921534232830f0916003a247c4e3091e13c401485a712ae0cd45da8b97007e001c0ddcf070cfa091c1ab81bb1595255e1ff83ed0696061c139828503361c424a2c31506ae2e6a3c4ce3b0cf9169e1ff83ed0696138c0c384f104e60a140cd85a70e2302e442445a780920cd45da803f0a9a3c0400344e3891e13c401484e308da3b2433e82470b4e195e02480628b4f11b4764867d048e19ec32c81870052018c005804301060cd45658357172d138e2478111022637640c38273050a066c2d383ff07da0d2c003854f12e2157459a448f891e067c27884e3150e295c2a1818703a21a746ea812f0a2700fc53144e3891e067c2788029144627c4271846d1c0219ec34f81d10a86153c5de44e3805227c454e8b290a86074434e86a10cae091c031800b0b4e020a247c4f1144627c44fd854309c6298c24789f31619) (ReplayFast.packedGroup 6 0x2e345b981a50e3e154434186870d3e091c0e8806702fa00b464b81fb15d5051e5828ad1169a0a1413d8281063e057c5b981c3171a08fc0d2821912fd02760218b4d144601045418309062a0c4c0a38b9f17aa2f24582805b1d5a2b44575802d02be27cc04e8b8c80870ffc1fa8dff1445002e00583ff07da01e41a58f0480172a0c015804314aa2c942828bd5062a11a40058b4d008e3bbc033832d039d002e0218ad100f20164005450580862b4403c8505169a016401845058a0a0ffc1f6807906960c0c6f545059506011c01580670c96380c0368447863e32445cf42dd808e019a021ca8301360ffc03c83f5008637ec01840e1807a036a021c07900860ffc1f6834b06120c545cf8bd508ea3b5400a800a808701bc0218b4d01c22c140158efd0c96004c0d28b7281c32d3402181471dfa192c7018c91173e0b746c0814b0422038216ec48d092e2f545f7831f02ad051e184831506262e7c5ea8355179103863258e03022232445cf805f05ba03fa009c11f1b0205240a3844701c2004a271c309128908762078f0c81970c2471040bb806229ac05d8a5b00b2087413982850196066c0208a8314ae061c271850514ae2a0c0c383ff07da29dc1a5854f066a25c2282c55d1525138e5338a6b150e0eb62a184e2819729ac06583ad150e152453b43ad898a087424d80cb0a7a11c401880bb14b6015c52f805914ce016c5398021050a09cc1f6850502be065428184c106061bfc54783ad01b9141602b8a5f00b2299c02d8a7314de08642828e9c875b182c056853a8197087401880bb14b6016c539805914ce015c52f8a5714d60fd413d828107f614740c18a6302be29bc11f8219019615641d68a7b07620e3c4f340cb94ce29ac142827b150e07140d380cb1305147610e80310176296c02b8a5f00b2299c02d8a7314d601041fa83fb09c62a1c2ac83ad14f60ec41c780a711490eb610e851306060eb2271c1a71d76194a1d6c21d006202ec52d805714be0164533805b14e629ac37f8cb5151e2a1c24e85590df1087601880bb14b6016c539805914ce126402b8a5f14ae29ac0108a7f043a069c5438a77060e1bfc54784a3075a13147438a8b08ce38221d6ca7714d6295c1ff828504e60fb40cd8a830696061c271421d94b601645358a7f02d2296c02c8a670082016c539849902921a0c34f821d15061a046ea8f0714c611f400a83ad02fa050c0fd811514b90eb652d805914ce010402d8a7309320524341869f03a2154453b40bb806202ec539805f0232297a10ec1870a9a074205dc09b017507be229802682172b3c0d28b4881770ffc1758e3280a70bac3644031843a29dc0188b9700920eb40298aab017607bc1ff83f506b214747528b4102b6042c003451d8062014c05d81ef001614161818512875b04440898dd90911087610e833300a602ec01881ef00160ffc142811104e60fd40898dd9032a0eb210ec111022608742828dd914c5141613982850252065410e8053001602ec01881ef08e2044428e8a5d0d92156476d8505007a035c06d826102c1147601883ff07ea0d6413982850252065452b80530306002c05d803103de11c40888113098a156424d8edb0a06130419182db14f6009c3ca837d152617bc545451388e2147210ec00b00a602ec01881ef08e2087418183090a262e8c28ec5591bf9144e1ff83f51cd5087602980bb006207bc10e8aa70222044c2898dd91539144e024800b08e2014c1428273025200bc0ca80670c96193c70186db046a2adc2ac8edb0a0a3244550421d843a014c2898273050a04a40ca80310cb21e4c01e87270a3a2b8232cc273050a04a40ca81110226196401380b90e911966139828502520654029802b006200f416d89630a3a2b84067806b0cf204aa28ec02b0092042a289c053017600c40f7800b07fe0a1413983f507da0fec51181950a3a012401584711c42019c594864b0ab23b6c7018512846b15241b3421d843a192c7018053030605f400580bb006207bc23882351c42288c59485591db6144e2828c911619141624d81110226048c01382db09810eb676d8358846b060c08881131bb22c5210ec053030602ec01881ef1df201240238b3d02b62c520f7caaf14fe2ed45cd8049061200ac08881131bb22c84085c44317e100c605d803102162abc08981110246009c01e811515cd042e005865f063e01b4029800b006209cc1428113022237640ca83ad063e1cf41c58123004e00f4014810b15562a641898aad0a2a0d5455e8a9b008a02f44f9864b1d8e03a40ae821d1549042e1fa83ff063e0d7c39e81130222048c013803d1bb200a413982810216001c5718183046a05741028b8903de210445b80a901e6146211acaff13e619346ea823502ba2e22085c31f0e7a044c0888123004e00f46ec827305020c4c282851902ba08142898b1d15ca2e2c0c181ef116e03cc085451384f60a0428a83550485141618f81130222376423884ad0152144c59481831d2a1412289c31f022604446ec8471095a15242828183166a157c2604505909e157c139827b02ba0b2442243ad822604440918027007a376452b8a77150e144c2a4818314ba09cc140815d14de08140f789530197157c549403180a6044408980cb14ae29dc533867d150e069c24985491bb2298c018818303a21a7434d8dd50e26))) (q (q (ReplayFast.packedGroup 6 0x522271c29f11751256030873c891300fc64b44459bae1c3c0ca4443856a181221ec14d1cd110c620d8d54874f12a41d3830087f718dc2c6439d84f209b40cb436786be0fa421843458c52370a17ac2bd0e0908a613f826f1e31089e0e281c900e23bb2101c0591cb506ee0dd835e83e713fc16841bb9cc2016c1ac41a5858214a43094149806e064c0a140d586820d1420040bb8452099c1134011806a004436f40b3874216ca04fc1f3026101ee02b80fe80df098c0b04053811a1402009c013034a02ea009c00b00f6004c18185130d9201ec00583ff07ea0354018805b00a60d7a009c0d50025014e24f84710ab20be4260401382920d9c03780530062004c05980410042002c03d8471154e00ac033864b1b0238dc02c8b3d0ca62e8c26285590936140404f846082930d9c03780530062004c059800b00f611c476a401380822e5c10c805f00b6004a059c333006201bc1b3800b00f60a1413d81bb0292086402d81c30166215432f8a1a829300c4020805300de01ec0058aa70a2600ac033864f0db605220ddc33300620104029806f00f6002c18f8aa70056019c325864f1b021b6c0a4849b1c6e016402b8b3d15fa2eb41fd84951751052611a8ba280a70d9c03d811100a600ac01680d509122a64756815f155a2a9406d82030b922ae206ac00b00f60d9c2388e5c80a7014c06a800b00f611c4262855902920d24280414986ce0354005807b0092019c3268dd505d6052423881131d4a390421e81bb0692025a0ddc00b098a05f40c98e011c5a2c320a4c49b0ab2131422f82f5013f027c262827307da0a0430580dc81ab00c403d82eb00da38dc02b80590092019c3258e0300923a941778af5071e0c8c5a2409f87fe0fd41ce853a80df052403d8323001601bc5b1809f00f62dac06a8031154600ac71081bb16ee2dfc24d8b8307f70ffc1fa8659073b02b41ad40d580160d9c0378b63013e012408980d50692025c0be81931622019c3268dd5088638020a4c06f16c601b404fc30916cd01be0378303073a016c562836704322ce4023807b0016144c5bb8149035e1a0c32e8e43013e2a8a037c39d00b62b141b3821900be2be459c8047023e0fec551806b005601bc32680b305fe0be444387511c350fee03d8e4300150e7603d800b1c8600c21b3c015007200c2196c0cf1051074623d80391cb901ee03d81a58072397c005410b8aa21c0a06ac113005200bc58883490326025a03dc031021619e402c807b034a03545508b3d1c422d4206ac0310cf2016403d810b034a035402b8041091a0744015802d15462a9c54d867d156e2a642db88a108ce2a942228ab883a31234018804100ce192c6c08d9103a2069c7208b6283a312347208ba281ab00c40208b6f155e2d245ec802b073901ee018867900b2042c271807b17362abc5a4802b1d4901ee085867909c61a6c085867907f6138c03d800b098a00c402b80590082008413983ed01aa122c7208e3500561b1c23d8aa3155619f436d85510946196406e8e5906cd0356085867907f6138c03d800b0062015c02c8b3d15fa3a145d484a30cb22eb203dc03100ae0164020819f014a01ec5cd8b3d0d36364203dc03100820b4c03d8aaf169200ac24c8ede80f700c4020867f0d36364459c8aa115ea0cb42a8802b161a1d4c445806702d20c94325864f01aa1a7c56d81d1017a01ea34dce3b0d0d19fe5558b41005628846c844e389c62ed41878b968cfb2abc54d8aa1157a0c3c37f43fb8016156c018867900ae01640858041175a0fec015802d09122abc54d8aa115320c3c24588a1154a0354223c32500d90fee018810b0cf20164005855b175a19f42238ea516910a061fa827b05020fec2bc85ef0c2919f6245830f1c8119e60858e368cb31314305855b0a7506960d2830f088f0c245da41a597360c545cb410b8062018408581648293124c3298149035e2b12085c031002a196408583031e8e002a085c05b00be018402081a5155e2c045678b490216111a0d2c04100c2017c02d801307fe0fd433c835e80272b2c57f8aab168201ac015806f034a004a33cc0210016131423e84a508c2016c02f80610082154433c8ac315822a5c246802b00ce192c1238d810e163a1425a8ad908ce15b456b467980be0184035864b1b02013408c8af48cb309ec018805b050a01840e1805f0042002c59c8ac516de2a8c57c8b67091a00ac18a8ee11dfa2ddc3258247098a12946c0870b1d0a2dfc7438b7b08ce12d429e853b0c162e0a28ec47b05c107be088811303dd14161818066888f00ac77e806f0027004c325409d892e1ca2021cd831c01002e5dc809d0086002c559828504e6065c05b814684330444089812300c2009a0e7ce291c0102765b98043164a04440898a83005e027402d81cf004e048c5a683570cf62f9a0e7c00b00722aca04ec00b156604440898b9f013a2d3409180590072009a0a3c1130072024204ec043164a2a0c01783091d49010e08881131bb2010c58281cf16e5010e5b98a8300862d340a38b9f013a1bfc5f7806b00da010c5a68147173e027465a8be709461264020864b048e3604701870b02960bcc223821107162f546e98551096a119c5f541cf828e2e7c04e8043169a015c65b8ad0828f017c02d8a8300822b44582809d00862d340058ab3006e051c5ea848d1142) (ReplayFast.packedGroup 6 0x9cc0cd472f883e315a04cc4130131089e52f82268bd3109c2f440e588360392157c2af0e5d1cae1508f2480ab01543954b8f87462e3a5a0c4271681139e09184e697471c3c05c4b9f84da090a0eec0d103b92e6e1f983fd06bd2e5e21383b0971f017c1804b8d803a00540484b8b895a11825c4c03905c92e0e226830096ff0a8c2ff4b7b84ee09b410340d78182035a5b1c12116c52dde1a9816896e70b642304b6f87e60ff41ac4b6b98ce04546284b678542097416382791e312d8e092819696bf134c00941dd86ee0772273c4ad09cd2516079894496b706140c18c5289e31144278420d84ee08325a6c121169900de01b809696ab022c013420f88a6117428441dd83ba3aaa057c44d041d005e00b8015015d2d460758106969b048c0b04b499a2a34bc1878c20968b0a847534b419d8a0d6259ec87b0afa220a59cc47f0b112cd611482610cbd115e180845706f52cc62be8724965b015c02c89449653115c2268588964b3c140b24b219892062464c455786020d6221ec41d01ce046a135c3630aad08961128f2c831f02040c74225887a1a2a0d0c1a1037f092c16741a1999a239c66681a108560aec30a8c630a1a163454c8dc31276165449c8e27053a236447b88c3039a05bc14882ab03b2175c13581bf0d62046411241a1859e098c47382cf0496095c13181a0959711bc6d58524955b36ac23741a1927a2b2c14f82cd1aca0aa420f88f703b224e446c82910b3a1444301872f0e821ac411181a115592b2e47b8ac9159529ce2bf8a728e4705343914b1d9b5617aa573c1d915cd2c6e1c88c72962b141c5698d008e271c4c47b477185761dc2588c4b300d92b5e240858a95a72b4c56b89c895a715fc569407b960a01ea266c02303c21332586c54b19d52c1e15d8aae960b008c00f80ae90d710a44354aff84c204e40b04afd8522102467c4a8f95921bea0dec0eb037910c607384308ee309743b84181851e06040f881e9151d2be6778897295eb0ddc063828308012bc62548e0e94af1d1452b4aed86e20dfa575c2631ebd2b9e0b7828f0c712b9623e816a935b36dc2628ab68e0b1c1451d897909ba2932382c9ad09b21c124d6c9ad12ed07ce15281f295c70a941454ae1826e066225bc4bb096d2b7e0ca84c508fa140256dc2bf08562b44296861895b30aac6964ad78b022902569c57d137d2b4621584610d3e14cc30c4acb9b3624ea564cdab1e792b164d3824d13a52b0e0f1824095830f9458d4abf829a0af46d84abd85ee0c9254bc1210246058a134c26903ae2a5a53bc0cf14ed2ae609a808f03312ade226853a956707841214aaf853a0b32556ccfd10aa340a555c4f50bed2a9e2cf80ba954b10745244aa38e7e1f52550c56d0b6120a615f8828953b033c2c081f69537127c230443d9aea11ba0dec1e1087901d60de80749533095c16741c799b2071c66a4a97848205140d94431855e16847288430951f1af439c85e6951707841454a879b561f524acc0cf12b12a0e20780cf1e7d29fe2078ea91e7929ee239858a94ef36ec0fb4a73881e369201bc037006a08124b1ca7312c627b2539c59d0b3e2922537c2b9068914d6297853494d712fc0b54a67882a1c323a4c1390e9128e62958ec0935b137c51c45b58af626b222ac45b08aa16d2531c4db031d297e09281230389297673985e6832339cc0c8453788fa140a298c5310a6e118252dc4550a05295e2868918819b27740664a55882a13d4386407580ea3bfa519c56d1b5a1622378c6f1072528c61bb8400945f026c2868e8894571cb47474a2987be0dfa0c7c297031e39cc2f64a27881613642f64a2586fe0f7c19b4a21882a13d42ff4a1f88fa36da105c0d3041526be15d89ae943b05840b58a1b894237424fdc0391cd927d631482ca93e714441598d7f08dd06d615985110369155e259855693e3167c1b883bf01ce0e5a4eec4ab0b610b2615d8623059126be311872691e3126c478496d8a5a25b242ec0ef10b9180e155860292ff0ba47828039032925c621586170c2a14b434f496d8a661b124b1c59b13c925160ed823e896f12dc23048f1893a18620d5c213035522ee17b842706b11b7e21386de914312742d8488b8e8a110a443c2b30fa906ae155821b03563a2a42ac4a3105e16c240ac427057e16b440a48298b5a186240ac5270c311e4e2ca84428c0716743014791884e12523c4c4f903311b7e36f83b08ea70cbc29684d0841704e41054751857e1c9e29387268e93034c10242d189ea0b423a3c2f706b90bee07882fb07691bfe09386fe8e7b0f947a547298bc205d414547278856185a055c0ad01551c7e1e5810c8d3b12fc34e417984fe09c414281788e27039c498457984fe09c410341df83be15e2388c81508c11c1626d896e8dff0774013469f8b561a7a36fc3f706b10ffe1f683ff028e0d2a0bccda302f20a2a364c451089a16d20bdc07502f514d629a84608d3f1694230469d829a05a2292c4d90e8d04ee09d816a8a43148429284608d3704cc0b5468385323ba2039c03300e50d9e211836681070c34041417f851e05fa004c307001119fe2458ece88df0acc7a8409f88de027a33ec2bf13b919e601689f28cbf0a847934443883e110a218c2af086119762118ec08cb310443864613853e23c22dbc2971e4515662098f308a2700f4779414988fa)) (q (ReplayFast.packedGroup 6 0x177c2ee8a70861f07c45d78cb517090b760ae8b5c848304c45f281f1175e020c0258b3702ba2d7454a8499005e1b2c32a82dc84670c3c03641f18bc2177c0988be5093e11d4230801b05cd04c60368bc5062a2a52041c083172a04c44508c050b7a2ff46014131972a176c2ee8be50b8e2fe45198c028107020c0988baf092a07c45f2823317f20e845e941f18106048c0988baf08ea08d2098c083024617842ef813117ca128423a846082632e540258b37152a00bc187846904822c2c25c864d1baa07c40984241810608f45fc408384222e540258b37152a00bc13e85dd05062d74120823f02ae2ebc65386810d0e37541238ee70106300c5e981f1074a04c46f0846917c92ff62ef85db08e616220f8c04b166e176c0f381f10a0e300a5aac44d0b5d123e2ed85dd0c61021e0438b5488fb11f424741f38c6a07ca5fbc3eb07e610da5fac299022d2fae15b8bea84a309446ed4bef9ace33440d38cfe97d709447724ba985662ea25f3c1890306339a5edc04b000e06145b44ba5850e2e925eacdab0df52f463168f5495d30a6c5744b1d963a24625d3c29d1d352e9602581969727012c1438275032d1d4630d8750972315fc6894b8b8b3a000a5c3c4090b02365a5acc2a509ee17e25a5c2a51ded2cfe25785d49607187c0d04aef9b562462341c16f039a1a0a574c2511c712b361518208956f166c6d48442951b098c08742298452197a538c5af18cd25166708c9503123112377c2b91c291a1614e80648cff060c62a46538852100231ec4230801164612a894489c3103c642821c845b04cc0cc422b845a08aa25cc04500cd073e024802f039d11ae23484b4825b11b42358dd509c204b42f181e70b1512162368be689070b3c163829f0c5d1126234867e875b131455b85008513104c5ea4233972a172c5f241fd808e0eb20fdca8d0b721714548814914f9013e027800c83a7177c2ee84ab046216c20acc5bb16f901ae70b8a79061e2e62025cc4303a601ac0ac815b0242012c2408235170e2e745f584ab17e9012e035804b095a2faa025c1fd09a608cc0fd81d300d605640ad8b87173a2d94737804a83fb074c0358159024207f42418bfd046b17842ef8b8a83fb074c035815b0bc2177c0908b9d17ae12b40fe4233890a2faa0fec47d08c107ee0e9806b02b2056c2f085df02422a045388a75095a07ec23041d383a601ac0ad8a8102b229c42ef85db03fa171c2c48a8c83fb01ac0ad81d31502056453881fb8902314a0e9cc4300d6056c0e98b710bc2177c2418e2d17b607ec36386db176e3c14199823483f72fac242844883a701ac5f584ab03a6171c2e08c571801074e0358beb095605645c88b928293177c2ee81fc80d701ac25c81d302922cfc1f9812109060fac2f083fd05122bc45ac81fb0b722d5a0a4c06b14d212e459d81d3168607ec5ab8467061e39bc33f40b3829202e2035c5910e0e360425c806b14da074c0fd8a8d0b7217145488a7d01660844119868514c102ce2ef85dd01661c7453a8e971511164625c806b14da074c24685e107fa0a241f983eb0242120c2c881fb151a119c2dc84b515222bc470b8a788b23154453c451794f20c4453e41fd89520e842d7406b83a601ac0fe830f008e1bba0fec06b1b021c1c0e9848d0972177c2ed81fd15d22fac24185e107fa0a241f983eb0242145c2338ba717a22bc42df8c0083fb01ac6c087070d0e091c0e9848d097204840fd848317d6145c023846508ce07f45d38bed062a3be418e870f1575145e28b8315096a15445f745178bc20ff414483f307d62e645e08af11c3101ae02381d300d60c54187804d96d201343298bbf17320d5c56641fd88ce2f02035c1d3097217841fe85df05120fcc1f585db0242120c03581fd15e22e042dc8ae916f907f65f5804716ca07f40fd8b7c83fb119c2dc8b8109462de40048b6883f7120c2ef85db03fa1642035c04703a6123425c86530a2e2efc2a8806b03fa07ec5fb8aef08ce00b425a863d05b901ae0238653090612340a582110bc20ff414483f307d617740908b0317f62bc45d2806b0c96380c75e84989607011c32985df0bb616e4581451783a6011c25c8b4b0a2e01aa5a5cbeb094612942ef85db175616e45748ba696072b5c5fb4ae983fa2b5a0e9cc430972057c5408b4b008e2dc42ef85dd176e32440e98bdb06ae2e7474e8ea5042200ac016871d15622ba45f08071043e317c58141d38926069c2a481d299230ff41f98b9b06b612945f54c638422318a25cc16917d612e47684c678b363012631cd8709312a6e2f085df1535315e24185df0bb61622629c5c71519312624f81689723176c2dc8b291721310e1818ed098430b1c31848a18bbe17744504bfd970e171c5d34bf9972a17046024bf58b822eaa5f8c57b09a617925f7c54516ca12945bc4beb8bc2177c090848308c1012e02585c717d92f5614f8bd497cf06147004bd9830a310a44acbd91162137c44a4bd989ba136c44b4067805e019a24cc4991c612316490808111892f5631585fa979b097c6b88bc9859e0aec3174bbd853a1f4a5dcc29f0c520b425d8c53308560d625d6c2b50fa92ea62ec816f1eb50cc67788583066127c615a811a8d3b10744f8443d84b61a72041c02f0105082e156843c837b096c0de409f84c2082a019c033013d297e142801309a6) (ReplayFast.packedGroup 6 0x1efa236c7b90bb2083c15b82a908d9123e1618b4c88fb1e7457387cc88db1f24573879887f3083c15b873f07f21efc3d886030f722f443de43f9841e0adc154845308be0fe4236873f1a8111b63e6858f05110fe620f879907f21f22234c1d917510fce0b78e0487b70f6c3c385810f290f6e1ed820f0af60a2415c82b7057620643e487ab07e61ee21fcc16f051e0aba1f9c28f07e3107c0b782ae841f114c22f83f10bb635cc2c583f307b6176c0908b2f16fa060c0c28abb17da0d2410743f39ae6114c22f83f10bb6162c22e83f916fa300c3cc862d0a061e6c5f6854f17810fc61f8829f07e6097416343f387e20494093829f05160fb400984d30bfe114c22f858e87e311a41f8846d05360fca235cd01030a33121f9c45308be01bc2c583f3024234042358cc488db0fc4166446b830a1d7a1f8c46908d60b1c6b9806f04ae1d7c3be83f10ece1d8c3118a7f0f0111a60098da308d211ae1628b4c88d301bc14d82cf04960a3412b87630efa0fcc3b3840f0bda076439986a712b21dca037c123024201ba225c125024e0a745b18b5f051511262088dc487fb2a0c3ed43eb8c6a37021edc3eb07b61efa1f5c57f07d50fe63c3857f0f390fce3b1857f0ef90fc63bd84db0ef9036e06d810687d7160440443db8afa1ed21d2c4e5074a185c1f283f11b8209c426843a584da09e46e083e909a10cf634f8de6866316a4096430f826a0582113c8af0b3a21c2049c8951092213c26c88508097012c1438ba5032a156c113401d803a005404942dd884e0bdc285427d81ce09342cf82ad1b1508d62eb84070d7107f61e181fb880a0e220f8c4050679074e2c080e4839f11cc35541cb857235ca0acc5a90b4611820a5c2f7172d05260b88dcd0386368423e81948263109431282bb0c2904b62148610823f187415185fa823b14cc2968460808700bc02380430295042e24e857508c100d66b78e78800b01c401a8004813b128c1ed8dc081071314252846080d703ac077808680cf10ac197852d06bd013e1838d8d009d01462038330809b36ac2214029805201344a784d912a5013626f84db137500a64de895509ba2732000c001005100ce5a684b68003176c041800104ea09f42ee803309763082019c04b0bc2177c5a6846109420582014c001009605aa006c25d0a0d0006036803300022dc40008033001a2da41888b6c801b00340a48b810052177c2ed8b38805316e45be400f8a2e0c5418b8bb2801b2dc45b4830716c9000608e80330106012c026805100ce00040038cbf16462c9c5328b170092003c0148dec8003012c2ee809d00d625ac0b2810b0e121c1c6ea8e030dfa0004017800d14e9042e0858bbb17321534245846a82171544224846b0b32074c5d5409d976e2f5c5408b9d08da0c240e74067823a17842ed847b0a06156c5b74051823a012c2f085db00a211ec38785030a7a156c033800714ca2c5c54f80cb1655019e0c18ab114b21c0c55440518096019c0968051164e2f5c0858ba080a304b40288039009606142a78b23162e01246f6404d8066020c025811f009a04b404e8b23030a2f5a096c04b14ca0614542409d810600cc08f804d00d2019e5ed8bba809b0bac0258067013a001c53c802f009a1bf204ec0670096047408f8551013a016c1ab8563109e0594256848f0152095c6e8409d80ce047408f812d013a2e6c2f085df1c5a11fc0fd412d8aa20c544b388470402158a033c11f00962c8c5db8bd71502153c236802f0b4e3802028c04b00ce01445934067830a060c55a404d8cee36040268b43024608d423f8066809b011c026411f823a012c2f085df0bb611ec281850909ce059208ec04b050e09d40ca870f1749019e5e085b900cd0276025816480d30c5403640679786074c5a1403382ba00ca028c187153d00ce04185e1050e09f42ee82dd0066127c1ab855d038614ea019c03300960a1c13a83f304fa0fac2ed85dd026207140cb805100ce2a245e78bbf17d207c4189854f0f1e0c3c4b34067809601a40338b1f168e29f40fe8bca80d3012c0038b43177606140d3854300d1019e025854900ce29a45328a85034e0614034c94b0f0a0c3a033c04b062601a45a78b27034e124c0238edd00cd01a60348475153501a6025878f0f5206140d38b0e80a3012c2ee8b6d16762da45898b7914da2dd42498047062600bc261846d1dc22b1c02d873100a2055c5c08069013a16ec2ce8b7d0fee11cc54d409d823e052c3e289df0d02165c2f940698bbe176c1298a7b02b101460258b13005e011c1f983f90766228410881cb00d100ce025828704fa05241aa81c500662cec5898b8115f602745364033850609f41aa82490bbe0e940288b4316a62bdc5348549008a00bc031864d08ea18342898dd50abe2b745a78033098606140968b5680a30ff40288bfb023a2a421fec3551612298408ec02f0cf5014608e805115120276017809c80a3125c028821f02961a242ee81a70f4a1e8c4c28a9b0b2e118c25d844b0a1e260a1d2c28304fa09240258b2b000e2c3c5998af3034e152410f87a313060c3e25d8a9a83fb06140fe42dd81060ff41f98359048311d46f441f180962cac0c28be88263157c219862e810707c45d78083152a0c245e2408382622f9404182dd02622f9412085e10bbe17741878bff093611d423087f70716))))) (q (q (q (ReplayFast.packedGroup 6 0xec405480f31d2517de11a8df908720f9c1f484030bee107c20e875d0bfb18941eb87e08bef175c16b82d50dea1cb42f982990a4a1d5a2f9c7fb0bdb0a642f0c5d705ae0b5420386f514550f5e45d860b1cf1088611082351bf210e41f38403101608d416b82d50fd6189441183bf0bb2107c40886b91cf21cfc3c9422187ae17b44088421046a0b5c16a82210fd6178431288230bb2107c17b8df90d76295c72945ed87ae17842f385d705ae0b542c787dd0c4a18b4249880d100e100c208841f0d761fec39b8f0e8b1f0b5c2be84070b1d179e3f088030c4a0f8c20f88128bc308d421c45a989b213821ebc41d05ae0b4c2d485d90b360e4c37683d70a6916a620e82d705a60b542d485e10bae1ae437683930b2a0f8c3ee81311019178611a88230fd616c631284388b53100c2d3c2351bf10f5e2d183d6846b0eec1e383cd04690f8e20383e28b4736f43a08bac8b1f0dfc37287331d010f8e16b82d50bae15f46bd83e2846b0b5c16987770eea107411a86ed072616542cd878302621db211ac4090469162e2bd8288846b0b5416b82350efe104c361853506fe17642bd85810f06047c3b243d9853638ba1c2c38507b20e222bac137097605aa2aac1db159914d616a82d70d710f5e1ec83d70b360e4a298c5550e322462290c05b0e61145e20985fe859b2d6c1664513857a095c4ec450f8a4e13dc2b2414988461b8a00dc01b0291055600d815480a7006c02940058036001219ec01b067901ae00d806a8107006c041411d803604720acc01b02b1027600d809c810f006c043450380362a6a274c01b16e5139e00d8af0843f006c10f44e580362b6a266c01b0a61130e00d85348973006c4b644b78036148207cc01b01f102ae00d80aa894b006c34f40dd8036037224cc01b09d1125e00d895c88db006c362446180363d3a1fec01b1d0d048e00d85fc8243006c23040278036009a012c415155500861598d7c8037006c012802102421f8c01280210e9e2d3412d87c304c21ecc0ec824b082602dc788809b0ce61f7a090c02500421daa00dc1230242006c3f4876b08da058413087c304961ecc0ec83fc803700840be801a88db048c0908f210ed506d60b781b487eb09ec1fa861688bb39f45d644598ace13142b4445383c222221d2c47308e217da0e1c2590b6505560888f4f14bd052615e8171038605542ed82a502923d3c0888a8a82930a942ed82bd02e2297c6ee8148859b2f9c6234287819e2e1a134c2bd0e45049e30d83a48217049c0854251856e09420d7c41f13e101be13c806e830306240c041ab835e06aa133c26704d1026614f809884930444266421f857e2b42107c47115c905e614c8958824b09843a440f9857e25c2037c28702f1014e21481590c2901362138a388097186c168401b88b2006c012c453041d006e07c845902460494029801b04da0a7479487a680372d8c269801b0f4e087c3b587e90fda0874124804c8037006c012806f1aca0ae4025849680df01bc3b0405381f2116416680530e9e11743a542cd82460494136829d0f4e070c054874e81f3116407c82cd0fc5114e152849887b702343c442cd88b20b3407c8453003610e4236876a859b03e43a780f9024a04843b587e3059a388c31087ed0fd2107c1ed873f1af208746cd84d30cd61eca1edc2b30c0a221c6a685950fbe1ba43e142cd859a083c02942cd851a0a9415087b30fd2366c3998b4d0d4e092c12d87c303b225643ed40f9853a2d8c1ed82cd0abe03e2166c29d16c60f6c27b84d3002612dc16684c3094a0adc25c87cf110e1f243b387c709a30f2421c44b99e7a12e2261c06f0ef9129639f8d7904390f6e14e8b6309a6004c25b83db00a61d6410e872d1aea173c3aa84a50eb512de09281270bba0aec145448f8bb62b8a22ec123003604940908497053a1bbc5c981950692392222cc0210f19014e22e8453024a04840ca805316c5083e1ed820e88630764218420f8fc61dac2098df908b2114c0918121079a083a22fcd8f0a15112e1e6843887b70f6c24785db089600821edc29f059a0aec76182b708ba116429d84b70972117c66685b10ec20f6c2888d68897333343c044b788ba1164229845f1eaa1c42252c6030e99126627b8b62843f048c092821e892f0ae4225403585ee00d2249c3c71bf111f606184008493048c09385950b3a166c3e187df01e60af4124421f8582087a236c3cd05cd11ae2598d5687f30d8c03643db8b3a1d9a161c4251431087e29481c4841f13040b240f787420d72010c02104ba2d32010c20f056e0ae401087a305761f3c3c583f90bc60f6c229845f0b16123c14b812302423404669846b034e2bbc2f3402187f2178c1ed820f05720adc15d845908a6117c2d8858b08da00843d0824d0b3a34441618d6a804311b4229845f07f2178c010858b07b6083c22f82bb056e11642d881230b3a35ac5f782c30aba2a5a010c02107f2178c1ed820f05720adc15d845d08b2114c22f853b0b62162c07b879f0f5e073440f40f788ba114c2f1850301ee1e143d684db171503de091859d17dd00861fc85e307b6083c15b82bb08b2114c22f85b10b1633fc0918cc70042009410f821b18ee336413180f687f30fe4236c06f041e0aec3c043f9841e0fe403782b90ec10fe61fc85d9041e0adc154846d09263d6423e44939eb2) (q (ReplayFast.packedGroup 6 0x14fe29f85431a66151c69e45438a86153469a457998de066229dc1330af23662265c4cb0a751c661e5814a866314cc1984711885227e224ec4a9093a0c9236fc2f70dbd1c2623b84c08e07351468585bd1a8d1c060888a308dfb0cac1ac8db902390cb619688328de30c9423a82e885a710a416946e9879612fc55e466b826619aa371c3e71d5d0e0e2be8382837306e45cb46d383720ee20a7c2610266053a35dc0f10d7514ae2958abe85f70f2c17d46cd84be35cc666827704f21caa362c85519ad1aee07680268d730f2c4da80268d0312940d246778076050a320c01f060118fe27e84ed0241185e152825303b6197c39485870b0a087a15ec2bd1ed51856525859d13cd181e2288ca88bfb076454145f1879a261a2f6c6e71ce61c822f3c62313f10246048856e8bc3177c6ee445f88be1972110c2210e0116a6110863e8b17165428685128adf3d1c32c451f8c4a3dba270c3270695131e31087268833097434d43f59b66110a1f1c87d11460f8c31283f487c7228c1f1862b07eb0b3c131883487c722a4453883507ea218c765886f1e7a0f8c39f43f59146366c3968d750cde29fc48c886f0a1a0adc3e9825904de09c465d872f114a026c4c681c910ad0f8e6bc8e8111350ef6312858c87670afc2d68238872b11fc17042d78c821b9a16ac52d00a5088611087e504422014110877908120e5411083b31036176416b82d5056e1f2c20f859d0d76222a1cac22107c6102411083b3103616040678394876708841de8817100a1f9414f82bb0c3e0b2c3bc825f04b21eec1d987ca84db0dd40ef40dd8bba185c1fa826d01ba10042638dc08767102414881d90b0209340678f450765049e28f8126877b08843f2822105761de41de83e39ae21eea1dec40f0442366c2bf87330dca20141d9c2d7019e0e1a11cc42b04710e5616b8bf305ae0b54340409d8c16027211ac6050c0e16542868234869b05bc010433781be06ba169c5ad10520d341dc42398c2a18642938636844317b41d9822104721fcc1e18239076617c41de8813024620442f684090b520f8c16b82d51ede26bc3fe880f09b20cdc36987710dca1edc067838084730ef420c84e10f0617c41de841909c2107416980e70fa20adc06f85ed081216a412c8239128e09bc41186e904850b4e2f684090be20b5c16983950bc21bb42eb86c31046162c1bf44e1883a17b420485f105ae0b4c09181310b2a0e4c2b786ed0bae1b0c3bf838112d2033c3e04419877e17b21dec22100da10642f68409077a138220cc5ed08120ecc11087f30bb216a42f882d705aa0f0c35c881108260a242bd837f0dc21bd420c84368b5317c42f683b3044218ac2d486fd0fe516a61f185a90bda102437845a98be2189431585ed0766088440987f910461b8c1de8e810bfa19da1f1c5f10bda0ecc11083e3080e16a42f3862b0d8a20422f3c3e3080637222d4c5f107c6100c35a85ed080e101441185a910010f8e2f885ed076608841f1862b0c4a179c40987f90d9a208a2f3c5f10c5617b41d982210e061fcc40883c30bcd1c0e2f686f1877e13821f1c3b3044210e41dd83e30fe61bc427087f88de30ecc11083e30fe610e41dd85f1024604c437887f487c737242f683b308260f8c37ec6b910210f8e21c83bb09c20f8a374c5d70b2a15ba1f1c4110dd2104c21c83bb0be20f8c40087ff02621bc62eb85950de10f8e20886e9082610e41dd83630bda1bf41f188228dfb17c409889af0b2a20742eb86f1883a15ba374c5f10766204c3fe8363135e203a2f8c6e90fde0ad42f846e98dd2038c3f546e98bda0ecc3f082210fae1b361de83e3883a0f8a2fecd790d9917b62f687dc8adf0b5c169856e8bdb17f44068123026216542f6880b0bae08843f883b310060b5c16983c1083a15ba2fec3b3100608842fe87f08d8b1fd42fec2b50bf917c61d987e1044217f43eb45a98c563dba2c7c4b30b9913862ec82d705a60b5420d859b0be10ece1d983c90eea0ecc1e483bb09c2163c3bf44e189c21084209843689c30ecc270862b0bda18941dd82d705aa163c2d488230dc21a062ec86808cef0b4c33b45a9881213841d983c907760b5c1bf857b05121dfa270c3b307921db21d9ce5704420ecc36284e10fae1f643f783630ab216a2270c4211cae0ecc36285b11002138429a882289c3088427087f88d8b1b1421c86e38c5a189441046c58fce3ccc3f746b98786163a1d9c4211cae1ae41d945a98b521faa29ac4130c5610d21d9c5d9083e14d439f8671056a107c2108df907ce181448c85950a1a0ecc4ed8cb28d73100c21a86b90c5610343ec46b9881e10343ff45e185ae0b4c2f0469f91e21302344c0391b0917f61e085fc8d0f0f0c036456f8a6a15ba340c41f0de919ee17182e1002a2e0a33bc4b3063116a616a85a889c3136416a836309c119ce1e384930872184620986308bfb0b5c169859b0faa106c37845f783b6095433e45f38d722a8a2f6c40f0812202a2f0c5350dda0e522d3c62d155d088611084130b4d08d617b8ecd1175088611082350bc210e431686210fde107c2f645e1844208d472b84230bee17f42eb823505ae0b5421984030dea17cc39682990bc2149440345ed8bda1f722fec2350872106420e843307ce0fa42fe8235083210cc1f483e7083a107c21c878310260bdc73c88bb0e2a) (ReplayFast.packedGroup 6 0x15fc32f88e08337240426c821d0e661b9439686eb0816178c481857d01ae24141438d970d3a238406488ef054238f412983290335035e24983c707ce0fa41eb84388177240448581a9082637e41dd80e3121a103415285db0ed2263439f87410d86190c05d84d309ae135428b857b01ae01b4259858f0baa16642cb859d04421acc12781fb1205035e1dd867312062bb448240bb921a26343a186450e8236f42888df90846107c15a840d002638f40e4806d0ce602ec0d28903120a238405180b9036a1a740998089064e23bc37f840104a6035c10241c986c612cc2a94065905a019448040f78a222c72032c909003601940e488cf11720a5c2f1814108161b9c39686eb015203dc560850d0a722c7448640f7815237e46e48631077603dc2178539120a16541ae841d05d617ea0e4c9090bc6050445c829701023cb434787350dcd0196032882c836b10142f94065803601940d4c237119d06961dd842309262414481859b0faa0dc42f98741064e36f4236835a817702ec06789028177124c4828903080a074a032c82d017601920a5c909039a22e205dc909131a1d0c34b88b91e1606d2032c90d00ca3d5448540658c3a242a00dc907003602ec0328685127a247c205870911ee3cf439f8d790d82239c066c13304ba35cc1ce8bf116f5019648f89070036230c14b84df0816175c03288e70afe03342db872d0e661ce43378d750d4e052c47b82ad049a07640bf86bc82970a5c15b814b0b9e095c49e826f04e21cbc58e809b035214340e488d88297188c54c406585363b2c03285ff11ed033614b85d70afe16dc39687391aea1ab406688f7055a3cf40ec827d127a1af4498816f0bce2362066c57f0b6e1cb46ba829709be102c066816f11b2052c49e8b1d0b16110a0a5c2b70c4614a43af81a4819b137c205818e8177241c00d893b0c520d1416782790eb224ec461890700363cec49e841f068a0adc47b8629059e092c1548a6f11b2167405d873b11ce18fc0ec873f0d5e18240d382228177241c00d88c30c520b3c05d825d11cd02ee483801b1e7624f41a282b711ee167453788d902de107c2ec86290552247c147863f03b21cfc28d86090d1614342b284d31321006e41b89070ed6247c0a58c7504963c7c0b882b912723d5c054893d1caa1bbc15a850d028a246439f87411af21ac43218f0f1276006c47b84190d02167405d85d3084e088c06f83bb03ae033413d848e8297236449c891f0ac224f420f814b12761364205846f0e7e35e42f2857d1251052e483876b11b2158449e841f12721444158829d131a1d043a186b10c8a052c2e788f7083214c42a984d3035e2d9c47341af8b3a093415781d91e11052e49c89070ed623642b0893d131a247c1b18913083238f43a286750e82190c39f8665053a173c47b80b70172167404d807908c206bc06f8713084e0ddc17b814b077224a41dd88551cb62bf42e685d31ada394c59288e70af6092c27e810b0cbd106639f8665095e106405c88e700f21db22b0c91f12721dac4838b070c3e24ec78787370c8e1ccc353872d05320aec15885611ae6239c3b6cafd12511586483876b127601e42b0476b906e08dc461893911b2247c26e8907052a0204796868b0d1e35d439a876b131a24f23b5c9390dce3cec49d47678a420d7a3b2c3bb167d1d8e2cd89348ec323244a188ed0cda24ba11ac3c704691d5628e8deb0ad117ce2ec83710be507ee06781fa8d0323dc4988713154d17fe547893c874b186c1d242af85220aba2fdcd5f12050ed60a28f4c819b0ec41da83751c9e033227ec2a509fa11cc2ff427b82aa00540b8827b02aa086478d45a59206033c4704561853a0b1c12585d71ae6095c47388f70afe07640fa8e0b0a35148e040882489df35e4747891a892f1c8c2868553095e12cc47f83c7157903de29c842f1bf202a407b433d8c36049c2fd844d06790f962d284a5092e1d5219ec52306790e96093852913f21a041f284ef074a15823afcd65059e09c411881c488db0bac1c9415383b60afc129865f08da16ac0a98dda827304e40b545e78852179a3aec1cd00411d6e14c8aca8eb318a414f84f7032e057c2b4463f85661764573454d84f20d1229dc16f039a298a116ced30c5d066e0998461045a153429d414189b21374463412188c218fc0cd819902ea391c0a081208e8f12cc13581a90aa51c5e38b83ae8bf339946f4454382222bd2041c82f01050fde2a7854285ab0b544db42d387ee0b4a194c2a1065106d60e681b487b30adc1ec450f8c36143a265c17105e906062eb8180835717640d544918612124201ac7470996128c01a41df8c36049c15185fb08da0f9c2fc84ef092e05640ef45fb854611b42fd475791ba3c3c46d47558546161c2fc431b89660c6a3a7c4611b311d3623080b48e97167447740839cca020a394c49f075d01ce02280728e130a742e745df8796043a265c2f71c6e132a21fcac3087e1ca2222cdd7088a065a265c2f7084e1d1c3848d6f099512662ef849917251c6635d871885ab0aec16a474984c605a2398c4290c160ee2329c5dd0ca51ca631f819a84ff09fc0638e468e4710a441446fd86ea1bf2390c4511b591c5e17883b08af314642bc470985ee1c5a229c325007212f417440f581ea114a2bccc4902d21c240b0454d88f215e22a3c44d1c55))) (q (ReplayFast.packedGroup 6 0x48606880d3004d03360a7874e818f14b425c811d02b209b203bc17300ed02562d680f304b619f412281e102a211842d682bf054a096c21f867d02a2078c09040658102257a01ac5950aaa12e430c401b8036019401480350c5a20cc4d7898f12ca37245fb883d10760eec2be83ed1d021cb43998d750dca24642218f3d070a14342ca882b065a2b041ec8c5d04a100d64188095083e20cc0d48839006a06d441d84d9019a031a0dac421027d06a604a862b1076101441c84d90afa17943968d75083e24642218f3d018e14342ca85131055025641c883d0246189441d84d9160e02520c7c293163900d601a89650776063c0d483e31976092c419859b166106a64d7883c831f00d44c7883a806b00d4418413d8afe0a4c22e40c78eb6209a01ac8391eb20f8c0638034819b3c7c04ac44f012a148c62c40359eb200d46e4840307c620f4419883b026215f426c85950bca1ccc32181bf0ba100d61f18839006a031e4198405107613642be85e50e5a35d45d640358c4a20f2014c065003600a401a862d08720f1c3aa4035806a006c03280291eb2031c06681f0818f18b471e8dc907ce169c13b82b7017203ec23080c70e760362066c62d0e7606a44758935118e0334496403580ca00a401a801a819b0a1c75b8d0c806b26bc492862d1b9226bc49783e71eb2250c49b82cf0afa38f401a85a704ee0adc05c80fb0b6623f423080e70b3e031c75f8c8a806b1cec3b0402980ca006c01480cd027a00d209fc4130c5610da01ac92b1eb224fc2be82371d021cb4399866f1aea1b9401a8f3d00da23e41e18ecb070a033c474413d819a019400d813d1eb2248c20f891b046e234c5568e80827b0334014806500363d6409f829d046e04f426c88dd131a1d1433a803502831b6405c40358c0210841e382f7092600d41f3809b066e0ec209ec13d02821d5c3968d751e7a173c466414188161444110413d8c02108446e892d131a14443a186450392245c1e382f7027a124c0a0858107ce20bc47583af1d961c720a0c2f71ca6124a09fc0cd00ca006c7ac8029046e050409f840b0532149439687330e6a35d437286d5131a22d446a841f056a02042be823503f601b209fc141118e237414a8081083e0892066c02900ca006c7ac80cd174e08dc4928941128624bc20584d90afa0a6451387330e6a1b9436a813d00da0f0c0fd8115070904f6210838b06060f1c17b84931ca60f9c732882f075a39e438b85890e3a332c6318d2a819b3d640668921128224fc312858d087223141dd81b4819b3d6422780cd124a22f4491891b0c4a035c16a84db0afa358c036847308d503367ac844f019a0ae41de8d730ec103367ac814108420334098862501ae0b5435a8e9b059e10e403683e904de0a6c75c83a106c603642838e3d11120d6c6348c7f1a7e028c013813d000e01cc61240cd8282250c46488df039a102c49788c911be15f40b7818e8053019400d8029027e3d6406681f1923a248c661891a819b08dc7ac81f1126624fc15a87d508160a6439f845d1af215fc06688e883e33d64211821703e21364205850d04430a6458e4217926a2eb439f87410d8636f4496869d050e23ec76588ea83e307c4300841f0442088c76580fb0b66085c07385a11902321c2a48c788447107c20582991596232c2bf845c84431d6c46b421d9aee082a10bccc311e507c63b18935125a110c20d82b5081a0efc1b885f30e820c9c6de846d06b104fe014806500363d6409f891d117a248c14b8bad09de1cfa09fc0650052006c7ac813f035200a403281f112662304373872d1aea3cf476588f483e30ad45d681d30e7e192445f41a9856a07c454381a883e32304493866d11c904fe49f8935118e050414a841b0102089411b88dc8053019400d8029174e250449289371eb2250c787872d0e661bac372892f0d3a0a1c47e8ecb11d900a600d80651eb204fc490891d124a22f449182bb02621894373840f0b2a10e4399891b07761b940148115017504fe7ac813f03e22504464814101020a6437387350d1e3cb411b88de83e3189421c83bb1eb2163470681b5836a24ac45f88d502823c3c14c8f62836b04c42ca8625057600a62be844f0e4a3a0412587370596191c14d8afd0a0e00a46b1413f9eb224fc49a8943118e05040408295067e04c4312858d083a14342ca88dd125a0ac40e68f2d0d161a4c3758e710232398a05dc37107050196416890100ca006c0da80bb121a263c485829912063a3c39a86d50e661b943968d75042e22e42be840d083e0ad448c8443046a14343a588ff03f20f0c1bf838507be032408a80cf01ea07c4470874d08c2134c0518199027e009a10bc4df0102240c14c840d0afa1bec39987350dca1b540fd88ff09260fa445d850d163907ee1e18a2903e106d600d81b500c9074e5ea87d4836b24144c7890b0176243466189028353102c37d86c1116d069623080b88347114c05c40bb8c42391479985270b262b047298567014e1452032c01b017601920cdc82f06f502ee41689090176240414c819b121a107c56581a8833702ec48084d9043a1cd432287330c861cb433784250532175c7ab88cf0562066c03683630966072413587470a1a068c28d81d7034a241424b890311de15f41e185cd042e17520d2c20b078223bc15f86190b2a174c2e6824b0af6) (q (ReplayFast.packedGroup 6 0x86010806113d201fc033803f149e283c468825f053e35cc13b859d024a110c51f87411b7a1a7452282071da207740d5407f8042283c0338977138e0a3c01f8a4f053e238c2e7899b07e227a2033c021127101860108061141d00fe0108a0f0576187c01f894d127100fe0108b03141d008601f8067053e238c010407d828a1642033c021007e0a7c13185cf0c260b1c13b8067019a05444a4895b12e626342ce873f0e821b4436186cf1b7a190c34e897503ba10243cb8125043e25bc0d5806d09660d8c1e1831b0b9a0c642bd8049041203241c083df06e60ce403f807d029d06ae05b80a30d71054614f85cf122a26044cb859d08861cfc3a086650da236f434e899903ba06ac204829509ba02040a8811700da03241e58f128357087c4ca40cd92f6267c4f68a43019a28f410f81dd016e292404d820e819b102414a84dd0102090c34586910dd6191c35f869d022e054452480c90bbe28b2033c021007e098c14f85cf04190086066803f0396230c01f80cd1ae60aa412e861300ce24f446c88f7083e26340e6816f0a220a542ce80210e861a5c0d981ab025b1b1466d40cd846e230c01f8f3b11ce019c49e828f11b223dc20f846880cf00fc030c29f0b9d00fe11b806113a626240338035019a14342888a13085600fc195835f1412026c1078a02819b01844e9895f1312019c01a8295082a033415581cd052a00fc504812d01360882096ca03082a1a74376842b06561a341af80b1097201e47a98b7e80c3019c4838035025a26242888061142504b64c4806712be241c01a8295082a0184066ca13025a107c269809d82de073406640618bee0182033c23712be26244d3829500ce284c20f809d08d2274a04ec98900ce284c288841f12be05bc0e68035082a176c1958245084e1c0404e4245920e00d44c480671426257c0b781cd1412144420f859b0c6a008404d8119048a01ac0584245991a196c64440679312257c4d38067134e274c0ec82b102de0a545628a03019e10242c0815984461a8c354851b0dae0f841c34067920e00d40ac80f3181a1c8c21484150bb60cac0338701014e0d5c04386fd0e6105665048035140607ec03c815884870a544c94235839a0d3a103c2a3040e05ac0b085870b0a12844ee8dd105f6130210fc0b91c7a021a106ce3d0912287204ec09d0041078e771874282f7075c61c4159882a0afc3868db9016a13ac0f180f9043e05ec2fa82810bc104b615183ea823b0a1c7a18222813b026c04e40c7883e2a9204ec4271d12142c04182ff013900fe1518429082a176c19580670e02028c0538087004e1c346dc803d09d600fc0638159025a18642f7820c80cf10a420a85db06563b04285870100ce0bfc043834b1b7204740ac83750502194a110c20b0d3239c2030c2a303b6049412a82bf00c22cb4051802702422d42030c25b016201ac110806082eb10ac054817484430cac215835b00ce096c215832b04e609bc15f8415047e090c24a82d909cd078e27584fb09490276043870c80c310ac19582bf082a176c760835b013a0924122824300c2078c0438db909c905d629c8ec080671a6c0ba85850065083e34e8df10415077e25281fb09023a820d6c1ad028506fe079825b029a27440838161097619da0dbc2a304aa076c01bc0b9016e028c01b41b58242041a06ec61b0856164c1f78ac106ba12a406e41a38c360cc40ef4095824e186c19e80fd0b560f9201ac9ff006a006c10781a3036a274c2ce84430e7e1d043528dbd037e282404a89a7158a08d20d1c0350036107c50789890a220acc107898d0e821ac46de81b713a606fc50481a313ee0d8c2598531035e08844d341a385ee0f2c0d141b7931a1d0c34b873f0cca0acc288840d04b6093c05b82650522026c0db83b5134d093e71e80b900f2118408b80eb0961083e1078225846e2622107c95f141e137420f806503e30a5411240cd844a2444010409583ba033201ac01b142600d404a824f1eae274c5078a1109b207c41258261134e07645418a0283e318dc1078d0f03e22b12107c6371422083c28081a908b604cc56b89a7158a2e42127c25b057e18dc11c83b301f204dc0b0816b047a12f41e7810c812b006c01a8095142508d60ec8a0304470a4454e40959eae02540f0822184c207c609981a883c3274c4d38ac503b202e403c8153140506a60b581a902c1054e1488afd0b0229da04ac1f109a607840a989a7140602e404a8079042f28240fdcafd1d6e0a1a04ac7230a6602520f8c2bf03e207ec005861683f713b40a941f1934e02e403c8a03141e2bf433486670daa1b940a8828713ee282417b80f305a62ec404a41e182ea1d4a01aca13006a0fec4c4895f14220a5c2058a0f09ba17ac39a868f00ca3cb201ac237006907263728287140500d601a8a12837f1a745014035806a274c507898900ca257c206829509ba3cb43488647022e0324346871b0d161bac0e6826b13ee06fc4d38261021e280c1e5869d141106fe6868a02806b26244af8a0f08560afc0e684dd04b6019420682951e5a1a2c348868d0dd6191c38d811704d603244fb810f020e0eec1e580df140628246868371083a269c01a8396836b05340de84cb04b60294050830f004d03360b880cc8353128471e8dd082e70f2c36f40f181da03c40d2415186c60cea0a7c5a9090d) (ReplayFast.packedGroup 6 0x222407a84170506150c0f6832f06a2396c085856302be04da085c4f30326042c0b24163816e029c03b81a506ee055479a802102122e5c0b182fd093104d6000870080ef3cd403b8021017202dc04480a7004e05540fb81351726058c768813682c70ddc0828417037104de1bb888904fe09bc0cb41358172022403b80b7014e009c0fb80a91e6a00842a3819304b6374443381648267270409a8133138904d64d488e9138e04d4268413391d226a40998ccc826b271c31289cf083e18ac4e6842111d20f2478889c107ce3a043968d751a9a110c79589a28267271c3158625139a330c4e7409f83be2afc29584cb0266027c0cc8135015606f400d4133826604dc09a82e88267077c55f852b02660a740b88d99099606643b78479015205340b1825b0a7218c4121c86101b20cb4638420f89e62b820efc4cb0152132c01c8e48826705c456f8da08097281c025890a812b0f1c2b8404b816e284405c8423014e012c09985f1135628441e6807908a60bdc135404b8152262c15880a7142202e4038809b03be04841308005020e0f2406f8a0d083a083c04a811b13ae2854338806b00961a34500824312c1077e508842300f226ac0ef83c904d707ec50641df9422261c36c413380e2048450883cd1e25027e238876e812b025404f8a00812b284450383bf06e2025450b859b083a110c39f87410d8636f4143869d072e0e4c4d589d701be0bac12a8cb1014e028c0da409f940e0efc04a8a170b361014221873f0e821b0c6de81df0d3a26ac4eb8255013d02561c58a111c8a3ccc31083cd0a4e164c56080951ca5027e202837104d60dfc2bd81330666027c05c80b700e2025a135c3810b6a0dfa132c4f91571094e4f6824d1395072650489a7004228446cd81c90e6509462678020804b13d401286890e79093e4a88af912f103960728a028053141c014424590ca09144564249849a10c2122cef11139049e2cd8126846b05bc53140bb877e02ea0cdc19b037508a630f8947115d0896143887a80cf02a421380c50656019c05a4221865633a210bc6371819083612b8f670b9d081e6cd8ad90e590136054804c83fb09bc5cf4095895202520b9c1fd02e507e601181f880a721ac297805283fb00640fb41f984c2048419441f786ee1c620e5c407039503be14b80ee8177101c05d41f3880e3d020a7c41b13610316053888c810b03140a74077810a01da0f6c4270da507ae166800683d307a4590818717b107a665e867f19d9079605c80b7000b001408741c5819e071204ec5110139078605f80fe83bf160457641db81e636220e5c5831de238441c440fd82de03f20e2c24d1e8104760ec824d023900de13b803681a3034410f41bf9b7e1a720dbc57d08b906be05b80a50357021c05c41778136082a050c26103b605340de885d15fe009c050817705e906a61848d20834717742158360832312fc1924005800a04320acc29b02b106365bb856681ef136c14b80f68303077410f417385ba029c05182db004d056612e82c882a70a8c16841518a2205bc3ae414f8aee0792093c59f10e9049676883da80cb0a3c158806481fb103c2eb828f010203bc37d872d0e6e146c32381ec80df01bc0e240ef89be02040c886fa81bb181c1bd40cd81d62aca04ac0a7060101960b784db0bae01940f48181046901962eb8f7103d629740c6403f8032005407f403598462d241858c12806700f4172402995a6344a010c021006a13dc032803500522bac0108035005200fc27b866b04c200cc114404b81de03ac230403f83c200d4014802104b615d405c808905d100d6010804b00420a9401a802911c6008401a8029017200fc6e5839d026e09e401082a512fd01fe12681af025900fe01082a50fa6064c13181a8806b00fc300802103e600d201fc03f004201fc04a8a130c520b3c2a68758812b143c010407f80fe00a401080350d9a3cec05c807913da272c0ec824d02a6290a03fc02100520a943e98a13006a049c04a84f70c36280c4d38b591696303407e81df141101960468a668097023427f8a66807f1054010808d09fe1c32010c03f054601940108a210b0a161c2bd804b1772241c5098a03056a102403f8a0903ba295425b81f9010d01fe1df83710faa1cfc361837e80cb019401f80210052257c3148f5c80cb00fc01080650c521cea032c22500ca274c03f8a130b3a00fc01485d90546110c14a816f055a1cfc31c81d704c200da03fc03f0042068c5048a03041e026c29380dc80cb00a40db803e80c30dc41df8392807f018401f8aeb004100fe4af806100422bac4d3828f007e2b140328a031426274c2c080cf03b216741fa81f680cb00fc56280210c360194501898913a61c440ec811d14110196147803f158a05bc50189d30b02102406782ad03b2056201fc9a7007e0184010807f082a13d40668a031312284c2ec841f00ca06fc50440e5878627da066c3a5131101fe0108989140627fc2c08d0d019e199c37281fd087a27da032c40903f60a1c1b880790dc2138437a403f807e018401085db0562019420a8a131406160420480cf01ca282452a807915fa198c6ba89190a1a07e4195842700cf1c04043406580ca284c0798a0313fe160468680cf0cc6199c6ba86e5123214340b981fd13ed01964ff8a0300ca085a030c021120e2ee400d403f8ea2)))) (q (q (ReplayFast.packedGroup 6 0x21ec44185fd10b503ee117817f0a3203ec21786c903ae098c11b81e310fd03ee0e384cf038e10e40bf81c7040a08bc07d82630c61078e211898703c508162118495045e14640ae8b1908f6075c2f881e3807e0ba20ebc22f01f5071e0bf822f0a3206ce11b807c82ff0574192817f00d9067e160887682ff057401a417b931204b60bd88d9025a33320bdc8d91312267c6cd872d1aea3cf44c082b704b21f4c1378ab7088606cc4cc412d8c4606a415d861f133a01fc4a486e70e661a9c6b9897d025a260410281d90446265a096c61f133a0aec6b9897d04c60b1c1378623035201fc4a486e70e661b9433e8999050e265a08acd79050901fe03b807d90fe20dc03e8871022a22b414f8ccd0c3e22bc11384430e7e1a9403f8859057235c4163886504960764155407f90fe0454456883700fa045c666861f115e089c22187410d62107c29e829f10e20ab40cf851104c60b1c13b8279025a2134395807f10c904b6288819f0a7a0a540b781cd1752078c109812c822b20dc43f8ccd00fa21c443f81150c4622bc1548f3c822b20dc43f826310fe178c31782bb053201f443882ad058e06a42f185d7053a0a6c4268865048a136c0ec824d0afe1ccc39c86bd0d4e05fc0e3407d906e21fc12c82b700fa3b2c16782c710ca09bc14f88ad03ae0834241407d90fe0adc41b8259056601f40be8115115a05ec137829b10ca0b3c0ebc2b704b2188c6cd88af0e5a2adc6ba83e3088606ce0798c3882f721fc41b8259056e0acc03e817d022a22b42eb8859109a05bc14a82b10596188c457889d19863a3c1f1872d01e635d428d817b0885045614f89f480fb2164426816f052a0ac415b8259039a01f44328115115a184c457841f175211bc28881d70e7e1d0c36186970366051411f80f3055e0f8a08ac1cd02de0a5415885d7081e03dc373857f046a22bc3968733022a146c37281d70cfa0b2203ec1cd02de01f445682cd0afa227203ecae905620adc114841f08de14444f9889d0e821d0c08c8dbd0d2e053c0d9807d07c50b3657481cd0a7a178c20786e70c5e08d439985f7022a1b94164c3e31b2e2272159c87f177a20da157c28711390aae111889c85531cfc6bc8e811139078e15981e30c110a5e316844a851f016c0908b4485070a5c4af4205930209344be40e781ce291a08bc28314220a0c49d89eb115a098c1568117139209340ec82cf051e107c2ce86050e7e1a941118a40822f01dc7ae8d71051e09dc154841f0b3a181439f87410cca36f41028a4703ba087c08b42058d3a290208bca3b04be0a6c4bc82950102103408b80c91e0a0812141c1a90502008457588368503008443f41f7804220da0d4c9390352098c507406f8582130c03741a9941e07dc0d489e90576184c52682991ae204cc0ec8d9b0afe0934539873301921a9c3218f6502522a343b2816a83ef283c0fb873b034107de3178021115506a645581f70352283c15b8939050204cc163848304de19f46cd8a450e661b941438a3e85033b2c50741a984b624e201ac035050206a41418c14854b000414442a388a22d52150c3cd03c909a612b82b9058e09c4134429199e21504679428f851e18b43128a52851f29443118a4c85131044195863c840705940b5823104050a165698c4085070a041838c2c850300d40d48311060a305a0d4c315062606a201ac03516920c5c1868d1684ff0c241b2427d89260b9a13dc2ff05f20f4a139c39f08ad09b62d989631ad109ae1f48df2843b0f2410e41f7804229320bec881107233340be83e3110207dc45586250c5622cc55b88b082fb20e4455888103ee10840fc83c9116205f421a8625116629fc439825384b20876079810c82fb22ac440883903f222c41e481f7043a18946cd88b30e5a29fc6ba8873088603cc0be421d9102333441c41f988420f2429a41f7910208740fc873f1af222ac14481f7116107e60fc88b302663cf47658872843b22040fc88b30266087412984430b2a16744398beb01e620e2129c8ab043a10842bd873f1af220e41e48535188222c210ec57b03f222cc45583e304a618ac5d6821d1161094e0fc88b307c615ec0998ae91bbe227c0a786ed0d860efc1b8840906fd087639f8d79188107e60998881115625a441c411f8826047a0fbce81113d077e0ef895e83db23640e688c283bf07344c441d599f62c3467a41bd807237d20dcc4390c2210ca0d2c979004221320bec5950dc5020e19584231962020c1af416393f619620afcb8d1b1e32c20aac44d14b5029604984e31126213426e88aa8063044401880ab002a051a018c1550222029401880870035051e0188a23050a09cc00984d3032e051a0aac27311c504de1df892881e3008431b40c788ea11ec2b44077818e01dc0e48e3d026d01de03b80f10e3e3cd409ecdef020d00a631b8ac50051031e06380f11e6a031c03b829d058e09e438f8444818f0a7403b82c7057600845de80c713d627b44f2840f027a38f44d0813783f20692063cf3500ee0a74163827905762ef44b185b300420b3c317853d026e02dc04d80a7034a093406381f904a6270c10e8d4c826f05f466d8d0903aa1a8436e836b0606111203bc26100ee098c0e4410b87ee14fc2a485511aa502262b18e4b0ad101de07884271e6a008405c80b700ee022405480a7034a05541bb8163020a) (q (ReplayFast.packedGroup 6 0x77c67d40ef90fe048407788150391048601080ef042e0722077c9070142241c0358907131227fc12a802114220afc03b823912be05bc07781291c7a02e405b816100e20bc40da406b9c7a01ac07bc0a3016d01ae09080f700d602e207bc255020d02760fb88f7013a24ea05ac507006a0364635409d925215f420788e7006a0dba048c09d012224c441b801b053a0084046893b053202d43388d791d1e24a205ac0b50136082c2e788f68123027446180f711b20244010893b1262052c05e89af02021b9c074872d0e6601e433786e502a205e447341519d9602d40bb88f68297027404880211276230c14a8931036e24a207bc09d0122008449d801b057209a40ba88f7127a29fc6b988e68123027441b402380460064048409d80363dbc31280bd030e02dc00d8625017a061c05c808d00f20ad420f862d020218ac04d80a901ee067404e84db02a2237204ec41f0296107c14c809d198623520cec8c705da22fa0c3c62b10760f8c14c81b7106505e61438928829707c446e40f7918224d446b840f01ed040600d81a9020202f428f8908820320e40d48423125624240d4810102663b2c47c813f127e04b65648e80820324ac06781a9121204fc49f8d9b0e6e191c20780fb85323cba065c14b119d02f648680cb11be20f449e8423003603ec65c89430c5a103c05e894081d305bc0e685ec817b006c497857d017201e404680bc819708dc41e40bd8a762322027c263008f3b440b54045825a25f2016c59f0b3627ba015cafd1b7605e2004c0091932302c065802b18160024022804718e6323c016800f192500b66058047191e012464a84ad008a31cc0048c990b92170c6508de3194500ae605802d192a00ac027402d805a0c7c64d405588e60152016c0091932171465085bf1946172c6498101033a31cc254856d0056302c1d5847f18c200b405e85050c963b1c0748211154216242ac80548203002425781c680db255c179864e8057061c015806d0202302a0e0c2610a0d01b60048e57003500ae0048c99077e24a40c38c0b00123264036802b063e32520c3c00919320e2c64d85bf0b8a172c6518ca1192619840b24101805632540048c99063e032e09780068057002464c82a9001232640158c73071e013e02482ab1c3a255a015c009193200ac0808c9312ae032c2e48ca08057001c027804900123264630802d0a0a192c3288d810de6061c01580cb19420df4166838b0b6632943058491193d061e0248c61005a14143258e0300123264639838f0555032e0278009093a0ff43258e031b020124015845507160aaa015c211047a00aa02ac2050d55013e02480091932328c22086cb0b8616ec32a8c931942013c03e80210a0a141c01681ff18c1013e6518009193216fc64d8007071a11042dd8ca108e61b1c36d82eb009e0f8c05c803905d20ccc168404f8842078a015cca7191d002660582f5030e326c00380090a96327402781d1187a00ac64a804909160aba027c31d05e9002617a8007030e326c0048c5b009e0bfa004c2f505fe032c61e8055191e302c17c82f5000e061c64d848b0092074464e846505a6002438381c1193d032e02a8c8f18160be400382f5030e326c015831d192a122c02480cb0a0a327c32581c183820d4c7018203045e0acc58d8ca280ab302c00382f5030e326c246804705fa30f401585050c9e091c18e86db0e16325416582d301960cd42338055193e32746508ca3098a0a4217ec2f505fa0bfe18e8c9485fb061c60580471936123417a81d1193a1194169863b0e0d0be60c3816a85eb061c64d8c0b00d2001a0c3cc0b000e061c64a832305490abe15786cb0caa1412179c6db05a1061e003835518e60c846058ead0c1a318429e8deb0666061a177c0210c6e3292176c7d50c921cfa172cc331a6e0a9469242db935a1c3216cc425130d0b566118335181106de20381b68523128c1fe41eb81c601f208fc57b0b0215f442d811f046907a6310844a830b07ac0f482910309093e2f1807f049d0b4e18184b485a30c0c1b242cd86060f12165c30306d90b26181836a85670c0c17942af860638d2155c30305dd01b61e0806c85530c3403642a5861201b214fc30700d90a46182806c85170bb40364285862e01b213ec31100d9029626980a484f315742fc4245864637aa11fce75004108d60258882823f047c1024065839a0192019c475006505ee0bd897c84530a642eb83f30dcd089e0b8829d05720a2a10cc0b700f9042e085853f04320a42111c43b04f9086629f85450a9633da109c10f003508360998a0b03f62812102c02100f9061e1b483b70cf104b6096899c824f049c1f14185928a061c61f81851899061e0c181871955075e06382e682c70cac2118539085e05241af80ad074d057e0b1870d02be19720bfc1d71ab605fc6b541d783ae16e42e28d5083af35742dd8d4a82ff16fc6a740fb9eb20082076c9cb019e290a01ac8e7019e24a2007c05d01f6003c0768035017202dc0388039004d00d607d800f045e092c03e8f110826098c130817e801f03ec0ae8abd03ae08bc02e8dd101f6057403680350f220ea41028e7b0432003c1718de515aa01f2007c00f176e2f1c1898a80840b0574036803501f60ea41178e7b04320a9417141e39d1a0eba0ebc0fb095a12ac2538b40838f00d4223417f90d2) (ReplayFast.packedGroup 6 0xaf4013408980fa05840148089013f064c05c408980e200440d4820502c204a4508895f0d062622038c07d02c200a404080b28053058403e80291e6a01c4040801100fa03c403880890252004409f8907002206a403e82051422257c34184db1312343c66780030142086c4e9408986460222040c011040a0202044c07d00e2004410280b9016e00144838081845a0b3a038c02908ee01f40a18019043d00a623b801100fa08140148071059e18bc15d82c7053606b2038c0290022081403e80f1046e0482014c477006e004403e80f1040a3d3403880f9005101c64ff801100fa03c40d48205004e078c04f840b09b205446678cfb034e269c0c78a12806f00441028bc91b4d0046038801080570a642eb8206802314f40088117005600dc4f08a3d1e7a1cfc6bc8e81146900de29e8011022e00dc05e8929025a23da01bc081006e060403e40818022009c01b829b0a7a045c03e89630122097c6b8827701021cb4620857b01a20822040cd750dd6110c4f68a430d3a292201bc53d0022045c01b80811b361cb46ba80cf0146278a040c53d0022045c10289cb13423cf408a873e806f14f408b840f00fa00dc4e589a11e7a1cfc33280fa806f103c03e8d9b0e6e191c07d402b866600ac29e8011022e103c04487370c8e1cb46ba808117ea00dc05189a112b619b44f140a39e7a03b2040c08112f63cf44ad40378022009c14d833300fa006c12f80371ae1022619980110a7a045c74086fb12e600ae03f801a802300ac7658071040a00ac03e8269008a0ac405180b1002202d406281a51476020400d820504b2022452381fb1481031600d82590112031407e8ab7146d031655b8974816b0ac41028a5112f603f451e4011840a004405a802b056e01f403880a304b238f40d5801901d603341518d89028629ac1e7401180fa031400880d901ea06aa008c07d02e60042058c205005601f413480450146254403889cb13920ac412b85cf04de02c44dc81d30036270c044c089002102c610289c9056e26fc7408cc30e5a270c3378d75123228bc397402b920e028c0388a13040a08d4141802b141206dc50140a38e12052a044c0f30e3d00ae3748010804f241c03e820500ee18cc0b48027005601f40d48077018a05cc044824b158a07740438ad503be15e46758c11054a338a044c07d00ee013411b81de809b081466e8261162900ae0f189d3142627fc547895e804f0814319816903c6009c374807d00ee08146f5808908b2031c284402780fa0134062802b03ba098404380b1014606340138a1b15fd05a6102863312c616cc0b4853d1a8e30ec0cc812f079e35420ccc2c9076e255a0b4c07d040a18cc03b81a912c616cc6818d4702d2154423a8d5c82e70b74051817282d3258c2d98d03035208142a4854f04da36dc001403b82c205a401d89b2826b10441958423018a124c09a8086830700841e581da82b30fe40be41538222009a035cb1102f900860ce801180fa008403f825903b6109c0798f030ad61f4c083827503fa0e6c05c8de50021008643f802104b6076c079810701920eec03589a71406072c508406b90fe03cc083806b1bdd04fe23a8dae823b047442f887900fa04fc44c8969003504fe20f813f112e054c4368d4d0e7e35e4740889082a7047442f8ecb10f104fe08e885f10f201f4315813f15d221b209fc87900fa22442ce84430e8236f434e83e303f2006a08ec8790036224403e811d10da251c44b829304b23a3c39986e5050e08741f1411d83b2093408e8a83112d047603e81f9023a0f8a09cc23b007202e2077cc1f1a3e01a40778d291da208ec01c80b90072313c65680691a5204e4132811b0306338a09cc6f909360522077cc1f00d203ba09bc1990237211403e811b07c6108409b813f10a104de08d83e300fa212c09b8843104a0f241294137826e04b44294137880e01f44128969038a210208dc07d108a046c420884b026e214c0a98ae90272210c15c883f0d3a36f412e87411976180c0be4153826e214c03e862b1986214209cc11b1082253441241378236210403e89691049048e23a869e8237046c4288d9b0e661b94143884a8237209403e89470246210c124885281df37ac6944051878e0f34048805101ca240c00d8f6d017a330c48540e581222412028c3cd078e024448283cd0036189c0a983cd0776263c1c5809112060e2c048837111c2242c2d2805080e326bc0388a09140603944d780ef1d0206fc4e940b595a60f4405a81371261039629e8117057e1bdc39340718a7a01c440a811680e305640a5821702b215f4105890710fe039474087330e6e190c3238261081e02dc05c81e500f201c41dd8bf50baa0324257810702721aea072c15912be08bc4c4816f042e15f407789d3120e21fc20782990bae3a04156872d0e6619bc28d86e5042a1ba405b80e501360dfc1ee811a845f056411b887e842f280c0acc159041726bc40a802b958a269c50189d303b221fc706802a814b02942278002840715fc0d241ff805e195c77341f7805e195c24241f1850218da0f1c07d004228420f0cc07066a30620dac41105b619642b78155002a0c040a4419d8792076a0c3c05f03c105ee6f7821281c302fc070402d805a18520bcc2d5186105de5748906824304840d4415182f626720a5c87f00ee241a090c705089e))) (q (q (ReplayFast.packedGroup 6 0x2e40458105016e040c04e808904761a24173805104b600b202cc09d041900b622686c902ca01641a984951ba2158c039805d005901ce01b8c8318da356461a807319810146005854b0a9e042c60782a50402337a022c03300a2042c768804502ca05ac1e9805584b6223a022c045028101460198138808301141e9403381120144020400b8276002c0198c19184a0a7c6184033806601a41528d22806734cc1198d18805f00cc109400b801604d409f8145028600bc01c8149047601520a4c32b00c60e7c098414597ae11d42814143827e04d40978deb00ab0154699413f826a30c409dc47505c211d474f802e826b04d409d8c2f04fa309209dc12f02760e64542800b01e904ee542800b026219ea09ac28500d234c4034800b025e2eec09a839901e904d6005812f177604c601780f500720b9c228844d0c820dea097c01b013a19ea01bc037183a01a468e412d9a5201a460f412b811a03440a04129893e00aa090c49b0055045e2cd8884822702840898153044103c623a80f08227018c0898d9e81df0284015813f0e510016077800480a30144002411583d20012088c2970009008e011800482030b6400240fd82c6001204ac095000903ee0af800481f3147c00240f585120012079c2a1000903c6111800481db09ac00240eb9d1a0012074c1b90009020e041800481cf16c400240d781ae0012072c4c70009038e2b7800481b7052400240d999620012068c9870009033e2248004819b263c00240cb85860012063c131000903167b78004816b0d9c00240b399760012058c0e3000902a67b68004814f3d24002409981320012052c7150009028e21d800481431084002409f885a001204ec3c90009026e1e38004811b108c0024089879a0012043c62700090206310800480ff1094002407d8c3a001203bc62d000901c6315800480df1894002406d88720012033c43700090196209800480c7104400240418082040202ec19f000901560978d48808b001419581350089014e002800108461044054806708bd0116002841109262e8c1a54041800a006c05c8135000a024400d8045009a02e404680b7013610441a48343021614341ab80a9014e03944678041010e044402981a3176214b41e9837909d1014e05e841b069a22e2026ce570009011605c8005003610446fc8005003604d419183d2808314f400d808d019500de14f8233185100d6002832b0822108c0da815f171a26b40aa8556805f19640024029824e0292013cdf9000900466e480048013056408e40058022009c00481a1000a009c0048011040a18bc014802f05620112002c005004e00244738205127600440d4807d0496093401b88f7118609a40328044805f009c00882050c5e0aec0028009012200a4022803511ee1c8c2d6850d005e1c24102802700120114002893b002206a44738d9b0e5a1a4c0f6825704cd00be1028005127600440d480270012239c6cd87330d4e1cb42bf82990bae006c03e851b005e07d201ac205000a24ec00881a9004e00244738d9b0e661a9c396857f0532175c00d807d03b22b647b2802f845205b409488c3053a02340ca4029800a006c0ba807c804f0014483400984ba0202002c011040a009c5e68027000a002413888e28013009c00282b900fa00441318029090500160138005002206a41028045005e098c0048ccd02d60514317812905760b1c146803502de073434189eb139207641268b610d6d00d603f820512f2256c4a8824f03b2080c1268db4805f009c1028183008a01fc01a802f12f100d6013807d000a09640b58129001205143e9828d002206a40b781cd0562086404d81b10d2a1a34706818a805302a429c8d60804f00a403f8027002201f4078858d002201f40788005035208140ef8cf5162a01340ea82610276171c30385891a0100a603e8077002201f40788005002206a410289d10242077c1998cf5182233ac036806880131d24002c0290012001404e4029806a00a40ae8080801300247658009000a01bc0bb4009801200d6002890680131c24014814d040a004400281a901b200d4569850703da3192002c02909420044004802b029a0012015c47509810016004807d005609640088029094202dc05c86f9000900be4ba8951049e1ccc372828712e500ae00881a9005601fc0ef402b80520574008807d01e2056c25082ef1822337401789570c9a37547738d010df233bc02a85c31a0500260148011094201f4004802b040a18bc15d8d7102ba010411b8dd08083007c00a805d01b500ae6668009804e0024037858c8013014c014815b00fe12842578011035201f428c8dd103be010402e80090392079c07880110352077c10281211822338c63d8333005e018c015864d0c9e375436d812b04fe0b5a029c02902b6057423a807f004e128400881a900fa081402984c101e237440ef82fb182233740208009039e07fc6804053802201f407880528057081407389ea805300ac01481b300e201fc12b825d013901c60388089013e0814131893a813f00440d4807d1c1a03a2044c263118501c6102825d02a100ae0d980290296078c483895f1312096c130816f13a600ac4d3406f802207c2029c2c100a500a6014847102c201c4044809f002208140aa806e813f01f40b0809f005101be0088205143e14dc30384c900de) (ReplayFast.packedGroup 6 0x2e4002800b02021834229400b800e000c0028020800f0224003800b018602e2005c003013a0f8c005801100fa001c06f887b110a168c0a7401180160194008400b800e022404e800b002600fc11d4013800e022408180468017000c0038103011200140058631013e0afc0918046801703b40058089000a02341ac812100e5002e0038103011202740028355171e055c0628b290a8e04d438140078112001400381210252036c6f540078112000c0028007017201e40e8804704c20112003c04f000a022400380510012000404e800b0026031406c80db07aa182c32d80f5015a051a009c00b000e014400280890012000404e84a900260c0407a805b00332c0408c8ace8017000c04e800700a20f8c002808900120004005811717be00bc01b400b8006001c028800501120024058842f167a002c06c802d002e3612005c003167a022403f8001013a1254768801902ce07045ee40078112000404e8bb5000e00bc044812f000f007468b8089013a007c1f1828b18463b4436c851d05c2001c628800b08c606240118d390d9208440218cc90462007404482e1013a008c69c86c9003e14740058ed1000e1b6462881891846345c1f1828b08c608440218cc9047a04f2011c089003a0e5469b801f1a2e02741f1839118fa040c2de8d04803f345c0448ce5184602e40248ed103a2007c003401d813a2edc5da80f501b600741ea80c4803b345c0448c2300923b44003801d184602e467281d1003f07dc005401d8112027400183e301b22ed45db80f51a2e00dc08b839101fa31f400b805701c5004e1d3801f0ae5000e01d82630046009c0448005000601fc0378e7f121e141c430829d00ce018c004844f012634fa001c03d0e1200ec0118027011200940028003005604840aa800b025a024a001c01d000600ec13180230026009c0448025000a00d4004844f0126341c2e08d32803b00ec0118013004e0224012800500a600d40298027004a0224002803b0046007401440538e1200f2001c03d0076008c0098027011200940028709006a000a01ec027004600f4027c089000a01aa001c44f0126000a01ec025004e16cc011812700260224002803d160a005c0278be117be014c0048d3880a7023407a832b0336038a027c027011200942908131009d00f601280270b66008c0938089000a00f4015849f01b2013e013803b011200140158b29004600242a3800301262cd44308d42807b00942d98023024e2f845ef8d390046004c0138089000a002406c8083029100ee0328071002100be04680188047098c013808900260094167806f009e09e4096814080270ae4002801300e23c7c4a680c50131004e01e80270112000401d802f00c60ae40128005018a35c402982c5002603ec0b88ed1032d004e269801301ea0214113802301b9014e0318c750ad6008c07d80dd01e900f64e882b9004e0224002802b024212846ce88e2807700bc0138089035e007c029402f846e001401380891dea113c014c0930015009e01382591d96043c070810c804f009c0e38263004a043c0c3810c804f00a412c810f004e11d401e80a2805300ec0128ccd04c60794086804d005e00a477a80588077009407381c30b66043c086823d177a3b2c01d402580ba0014012809d01d603ba012c263013a043c17b802480bb098c04e804d013a05ec04e8abc805301c403b80c700510166044805900be03fc05f810e80b303cc044807b0149008604680e8803b02bc27885ae800b0074010800507c5007602c8005800a02e405b84bf003a0d5c0e8856280b3001408a8059000a04444424059803a0bac00281110836166c5d687411b7a018443d401d800a02240c84005800a0074036805d038e157c0678dd700b101760108005009a19ea02cc12b030a04da016c2e5005a08cc14f8c26805b306c0348d1a803b0014010801d00b2071c016806c80b306f40e3401d80420134095801d060211345c440218142027406886e9072a02746f58021010204ac17180cb002e05fc072860f0169008637482e10db2083c37483951bd6027401082e10e4205fc03b80870a3a002c095811d0236137c11a4025838e00f40784005800a02240978005013a0224062802d092a3b440b24005813a00941f18089000a018c05480c50262036c03b855b0e1a045c01c803705460b9a002c245004a0224170851d072a37bc36c800500b20a7c03481e102390166005805902f2047202cc2a5023a0cd4625400596d6022404e80050466309c2dc805900e50016044809d1a3616e4002805980b200da016c2410259009604480d5005a021c012823e805b041405c80d5011602240928063016e000404e853d1da204e40eb82e706920d0c061805d013e158c03a8e3d043e07bc20080c1020e0984153802d04562692098c0c50482036a082c0890d1202e206ac08902810066031813101aa3d1c0828019002a09ca09ac0010cf604c4549806917c504b6195808d0ece036a02bc6d9068e023406c805700720d0c17381ef08a211f201bc0371a7230d41528d26820b0d0428e40c380720b9c22880c30db202dc000805703de03d2039c105025a01cc1528c36820b34ec68f8233185501ce14f812c80a3022409c80510112011a02cc08105450146044805102810116022805880bb01dc0eb405181123b4405c80890e1e)) (q (ReplayFast.packedGroup 4 0x3c3c39a86d50e661b94004800b001a216c0018005001608d40be8001023a3c3c39986e504490036002800b105a001c11a817d0002047478787330dca003406480d310f61bc405d8010801321ec005811f000a002c000811d081605f426c80091449004e30080e880230bdc1f1400381ae0f8a000c001003e03e400180bc8003002c00c801d0c02000c00880950002002c04680950656013400a801701c606ec730835700250056046800500160cac031835b010617a41cc827b0e1a0ffc047801480330234002800b00c605f4195804d003e004404a8001162200841ad85e902520e8c00c4021811a0cac0318701015600c407a839f06ea036c16f84cc803f002c00ec04d000e20b200ac063022500360038f12800b002c00a807701660334006800504ba090a00ac00b000a20b2009c00b065602341ad80ad002a036c003809b05ce0314416807700de3992005c00b00360234009803301a1004e0a0812b00160102008c0030121003e001801a8017001c0078d89000a000c0038011014e018c009800b025602e40e881e5038e3c144fe8055021604cc00781090192092c502804b03e62752007c0050006001c00880a700c6002c78281e5001e0592009c007017202dc00581c7007203dc04b8e4d1e0a07441474011800e0942005c0070256) (ReplayFast.packedGroup 1 0x800f0002006c002808d000e004c000800f0016221400581eb00160024006887b077e000a006c00b0d0e21ea004c00b000a08d40be8001023a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25546 : (runProg 6 (evenMask 217) (s25546,get4 s25546 0) p25546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h60 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u16 (R u15 (R u14 Z778 14) 15) 16)
  have u8 := (R u16 (R u15 (R u14 Z779 14) 15) 16)
  have u32 := (R u16 (R u15 (R u14 Z780 14) 15) 16)
  have u48 := (R u16 (R u15 (R u14 Z781 14) 15) 16)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1352,(R Z5723 u32 32),Z1352,Z1352⟩,⟨(R u109 Z2328 109),Z6704,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨(R u14 Z267 14),(R (R Z4855 u8 8) u32 32),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1494 93),(R Z6008 u68 68),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2557 113),(R Z7375 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3500⟩,⟨⟨Z594,(R (R Z5003 u12 12) u32 32),Z594,Z594⟩,⟨(R Z1815 u97 97),Z6270,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2781,(R (R Z7686 u64 64) u88 88),Z2781,Z2781⟩,Z3765⟩,⟨⟨Z1101,(R Z5527 u48 48),Z1101,Z1101⟩,⟨(R Z2158 u34 34),(R Z6488 u88 88),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u60 Z2962 60),(R Z4118 u12 12)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1381,(R Z5773 u106 106),Z1381,Z1381⟩,⟨(R u109 Z2409 109),(R (R Z6856 u68 68) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3298⟩,⟨⟨Z329,(R (R Z4887 u8 8) u106 106),Z329,Z329⟩,⟨(R u93 Z1531 93),Z6050,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2605 113),(R Z7509 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3550⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5025 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1852,Z6378,Z1852,Z1852⟩,⟨(R u103 Z2816 103),Z7776,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3854⟩,⟨⟨Z1149,(R Z5593 u48 48),Z1149,Z1149⟩,⟨Z2223,Z6584,Z2223,Z2223⟩,Z3018,Z4370⟩⟩,⟨⟨⟨Z88,(R Z4800 u8 8),Z88,Z88⟩,⟨Z1408,(R (R Z5845 u48 48) u106 106),Z1408,Z1408⟩,⟨(R u49 Z2493 49),(R Z6951 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3331⟩,⟨⟨(R u65 Z441 65),(R Z4960 u12 12),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1594 93),Z6106,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2675 u124 124),Z7555,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3620⟩,⟨⟨Z928,(R Z5053 u12 12),Z928,Z928⟩,⟨(R u98 Z1956 98),(R Z6418 u104 104),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2843,(R Z7810 u104 104),Z2843,Z2843⟩,Z3883⟩,⟨⟨Z1193,(R Z5634 u106 106),Z1193,Z1193⟩,⟨(R u60 Z2250 60),(R Z6620 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3061 60),Z4463⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4831 u8 8) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1453 84),(R Z5968 u68 68),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7203 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3427⟩,⟨⟨(R u15 Z524 15),(R (R Z4980 u12 12) u32 32),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z6198,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨Z2756,(R Z7655 u88 88),Z2756,Z2756⟩,Z3707⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z5462 u32 32),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6451 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2888 u88 88),Z7846,(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R Z4066 u12 12)⟩,⟨⟨(R u93 Z1292 93),(R Z5675 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2307 45),Z6668,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4531 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4666 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1356,(R (R Z5738 u32 32) u48 48),Z1356,Z1356⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6725 u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3237⟩,⟨⟨Z285,(R (R Z4863 u8 8) u48 48),Z285,Z285⟩,⟨(R u93 Z1498 93),(R Z6016 u68 68),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2577 49),(R Z7394 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3506⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z5008 u12 12) u32 32),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1825,Z6280,Z1825,Z1825⟩,⟨Z2785,(R Z7710 u104 104),Z2785,Z2785⟩,Z3794⟩,⟨⟨Z1114,(R (R Z5537 u32 32) u48 48),Z1114,Z1114⟩,⟨(R Z2162 u34 34),(R Z6502 u104 104),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R (R Z2993 u106 106) u124 124),Z4319⟩⟩,⟨⟨⟨Z35,(R (R Z4738 u8 8) u12 12),Z35,Z35⟩,⟨Z1385,(R Z5779 u48 48),Z1385,Z1385⟩,⟨(R u109 Z2420 109),(R (R Z6861 u68 68) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3305⟩,⟨⟨(R u103 Z336 103),(R Z4893 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1553,Z6068,Z1553,Z1553⟩,⟨(R u113 Z2615 113),(R Z7531 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3569⟩,⟨⟨Z883,(R (R (R Z5037 u12 12) u48 48) u106 106),Z883,Z883⟩,⟨(R u45 Z1880 45),Z6386,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2822,(R Z7786 u64 64),Z2822,Z2822⟩,Z3866⟩,⟨⟨Z1158,(R Z5604 u32 32),Z1158,Z1158⟩,⟨Z2230,Z6594,Z2230,Z2230⟩,Z3042,Z4382⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4804 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1412,(R Z5856 u48 48),Z1412,Z1412⟩,⟨(R u49 Z2501 49),(R Z6975 u88 88),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3339⟩,⟨⟨Z459,(R Z4965 u12 12),Z459,Z459⟩,⟨(R Z1654 u88 88),Z6134,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2714 113),(R Z7606 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3649⟩,⟨⟨(R Z959 u20 20),(R Z5426 u48 48),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u98 Z1969 98),Z6426,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2850,Z7818,Z2850,Z2850⟩,(R Z3990 u8 8)⟩,⟨⟨(R Z1198 u88 88),(R Z5645 u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2275,Z6634,Z2275,Z2275⟩,(R u60 Z3068 60),(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4838 u8 8) u32 32),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1477 29),(R Z5980 u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2526 49),(R Z7267 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3455⟩,⟨⟨(R Z536 u12 12),(R Z4987 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6212,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2764,(R (R Z7663 u88 88) u104 104),Z2764,Z2764⟩,Z3715⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),Z5471,(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R Z6464 u88 88) u104 104),(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R (R Z2054 u8 8) u39 39) u48 48)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7851 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R (R Z4077 u12 12) u32 32)⟩,⟨⟨Z1309,(R Z5698 u48 48),Z1309,Z1309⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3181 u64 64),(R Z4546 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4687,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1360,(R (R Z5745 u32 32) u48 48),Z1360,Z1360⟩,⟨(R u109 Z2357 109),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3258⟩,⟨⟨(R Z294 u78 78),(R (R Z4869 u8 8) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6024 u68 68),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2587 49),(R Z7493 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3533⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5014 u12 12) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1835,(R Z6354 u88 88),Z1835,Z1835⟩,⟨Z2796,Z7730,Z2796,Z2796⟩,Z3813⟩,⟨⟨Z1120,Z5549,Z1120,Z1120⟩,⟨Z2209,Z6524,Z2209,Z2209⟩,(R Z2997 u106 106),Z4331⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4742 u8 8) u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1395,Z5785,Z1395,Z1395⟩,⟨(R Z2482 u104 104),(R Z6869 u68 68),(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R Z3312 u124 124)⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4899 u8 8),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6080,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u60 Z2633 60),(R Z7540 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3575⟩,⟨⟨(R Z907 u20 20),(R (R Z5042 u12 12) u48 48),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6394,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2829 103),(R Z7798 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3875⟩,⟨⟨Z1169,(R Z5612 u48 48),Z1169,Z1169⟩,⟨Z2237,(R Z6602 u104 104),Z2237,Z2237⟩,(R Z3047 u124 124),Z4422⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4811 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1440,(R Z5868 u48 48),Z1440,Z1440⟩,⟨(R u113 Z2508 113),(R Z7010 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3355⟩,⟨⟨Z488,(R Z4969 u12 12),Z488,Z488⟩,⟨(R (R Z1658 u80 80) u88 88),Z6150,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2731,Z7630,Z2731,Z2731⟩,Z3672⟩,⟨⟨(R u84 Z970 84),(R Z5438 u48 48),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z2019 103),Z6434,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2859,(R Z7832 u64 64),Z2859,Z2859⟩,(R Z4011 u8 8)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z5653 u32 32),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6644,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R (R u60 Z3075 60) u64 64),Z4511⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4844 u8 8) u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1486 93),(R Z5988 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2549 113),(R Z7291 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3462⟩,⟨⟨Z547,(R Z4992 u12 12),Z547,Z547⟩,⟨(R Z1788 u39 39),Z6238,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2772,(R Z7673 u88 88),Z2772,Z2772⟩,Z3722⟩,⟨⟨(R u93 Z1070 93),Z5477,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R Z6472 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2928 113),(R Z4082 u12 12)⟩,⟨⟨Z1322,(R Z5708 u32 32),Z1322,Z1322⟩,⟨(R u109 Z2319 109),Z6683,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3196,(R Z4563 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4706 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1368,(R Z5756 u48 48),Z1368,Z1368⟩,⟨Z2382,(R Z6851 u68 68),Z2382,Z2382⟩,Z3263⟩,⟨⟨(R Z299 u78 78),(R Z4875 u8 8),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6034,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2591 49),(R Z7505 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3542⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z5020 u12 12),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R Z1839 u34 34),(R Z6370 u104 104),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2810 u39 39),(R Z7771 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3826⟩,⟨⟨(R Z1144 u88 88),(R Z5572 u48 48),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2217,(R Z6572 u104 104),Z2217,Z2217⟩,(R u60 Z3004 60),(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4747 u8 8) u12 12),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1403,(R Z5807 u48 48),Z1403,Z1403⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6876 u68 68),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3317⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4955 u12 12) u32 32),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1581 93),Z6090,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u84 Z2664 84),(R Z7544 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3593⟩,⟨⟨(R u84 Z923 84),(R (R Z5047 u12 12) u48 48),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1946 u34 34),(R Z6402 u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u103 Z2833 103),(R Z7806 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3879⟩,⟨⟨Z1186,(R Z5620 u48 48),Z1186,Z1186⟩,⟨Z2241,(R Z6610 u104 104),Z2241,Z2241⟩,(R u60 Z3054 60),(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4821 u8 8) u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1445,(R Z5956 u68 68),Z1445,Z1445⟩,⟨(R u113 Z2514 113),(R Z7030 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3375⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z4974 u12 12) u48 48),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u98 Z1750 98),Z6162,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2748,(R Z7640 u88 88),Z2748,Z2748⟩,Z3689⟩,⟨⟨(R u84 Z1017 84),Z5444,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6444,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2867,Z7840,Z2867,Z2867⟩,(R Z4042 u8 8)⟩,⟨⟨(R u29 Z1255 29),(R Z5667 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2298 45),Z6658,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4519 u32 32)⟩⟩,⟨⟨⟨Z247,(R (R Z4850 u8 8) u32 32),Z247,Z247⟩,⟨(R u93 Z1490 93),(R (R Z6000 u68 68) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R Z7341 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3489⟩,⟨⟨(R Z560 u79 79),(R Z4998 u12 12),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u103 Z1798 103),(R Z6246 u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2776,(R Z7680 u88 88),Z2776,Z2776⟩,Z3737⟩,⟨⟨(R u93 Z1083 93),(R Z5501 u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R Z6480 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2942,(R (R Z4103 u12 12) u48 48)⟩,⟨⟨Z1333,(R Z5713 u32 32),Z1333,Z1333⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3206,Z4587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4651 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1353,(R (R (R Z5733 u32 32) u48 48) u106 106),Z1353,Z1353⟩,⟨Z2329,(R Z6708 u64 64),Z2329,Z2329⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z270 u8 8),(R (R Z4857 u8 8) u32 32),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1495 93),(R Z6010 u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7386,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3501⟩,⟨⟨Z601,(R (R (R Z5005 u12 12) u32 32) u106 106),Z601,Z601⟩,⟨Z1818,Z6272,Z1818,Z1818⟩,⟨Z2782,(R (R Z7687 u64 64) u88 88),Z2782,Z2782⟩,Z3767⟩,⟨⟨Z1107,Z5528,Z1107,Z1107⟩,⟨Z2159,(R (R Z6490 u64 64) u88 88),Z2159,Z2159⟩,Z2965,(R Z4119 u12 12)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4731,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1382,(R Z5774 u48 48),Z1382,Z1382⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6857 u68 68) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3299⟩,⟨⟨(R u103 Z330 103),(R (R Z4889 u8 8) u48 48),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1533 93),(R Z6054 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2612 113),(R Z7510 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3563⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5027 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1858 98),Z6380,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2818,Z7782,Z2818,Z2818⟩,Z3858⟩,⟨⟨Z1152,Z5594,Z1152,Z1152⟩,⟨Z2224,Z6586,Z2224,Z2224⟩,Z3037,Z4374⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4801 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1409,(R (R Z5846 u48 48) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2494 49),Z6952,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3333⟩,⟨⟨(R u65 Z447 65),(R (R Z4961 u12 12) u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1639,Z6118,Z1639,Z1639⟩,⟨(R u49 Z2682 49),Z7559,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3642⟩,⟨⟨Z934,(R Z5056 u12 12),Z934,Z934⟩,⟨(R u98 Z1957 98),(R Z6420 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2844,(R Z7815 u104 104),Z2844,Z2844⟩,Z3884⟩,⟨⟨(R Z1195 u88 88),(R Z5638 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u60 Z2256 60),(R Z6624 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u60 Z3062 60),(R Z4470 u32 32)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4832 u8 8),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1456 84),(R Z5974 u68 68),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2522,(R Z7207 u104 104),Z2522,Z2522⟩,Z3451⟩,⟨⟨(R u15 Z525 15),(R Z4981 u12 12),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z6202 u104 104),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨Z2757,(R (R Z7659 u64 64) u88 88),Z2757,Z2757⟩,Z3708⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5466 u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2042,(R Z6458 u88 88),Z2042,Z2042⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7847 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R Z4070 u12 12)⟩,⟨⟨(R u93 Z1293 93),(R (R Z5688 u48 48) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6670 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3158,(R (R Z4534 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4667 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1357,(R Z5739 u32 32),Z1357,Z1357⟩,⟨(R u45 Z2337 45),(R (R Z6794 u68 68) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3242⟩,⟨⟨Z286,(R Z4864 u8 8),Z286,Z286⟩,⟨(R u93 Z1499 93),(R Z6018 u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2578 49),Z7395,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3527⟩,⟨⟨(R Z615 u68 68),(R (R Z5010 u12 12) u32 32),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1826,(R Z6292 u64 64),Z1826,Z1826⟩,⟨Z2786,(R (R Z7711 u64 64) u104 104),Z2786,Z2786⟩,Z3799⟩,⟨⟨Z1116,(R Z5540 u32 32),Z1116,Z1116⟩,⟨Z2189,Z6506,Z2189,Z2189⟩,(R Z2994 u124 124),Z4322⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4739 u8 8) u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,(R Z5781 u48 48),Z1388,Z1388⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3306⟩,⟨⟨(R u103 Z342 103),(R (R Z4894 u8 8) u48 48),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1564 29),(R Z6070 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),Z7534,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3570⟩,⟨⟨(R Z904 u20 20),(R (R Z5038 u12 12) u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6388,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2823 103),Z7788,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3868⟩,⟨⟨Z1160,(R Z5606 u32 32),Z1160,Z1160⟩,⟨Z2232,Z6596,Z2232,Z2232⟩,Z3043,(R Z4402 u48 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4806 u8 8) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1413,Z5859,Z1413,Z1413⟩,⟨(R u49 Z2505 49),Z7003,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨(R u14 Z465 14),(R Z4966 u12 12),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1655 u80 80),(R Z6138 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2719 113),Z7624,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3651⟩,⟨⟨(R Z960 u20 20),Z5427,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1974 u104 104),Z6428,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2852,(R Z7822 u64 64),Z2852,Z2852⟩,(R Z3994 u8 8)⟩,⟨⟨(R Z1199 u88 88),(R Z5646 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2277,Z6636,Z2277,Z2277⟩,(R u60 Z3072 60),(R Z4495 u48 48)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4839 u8 8),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5982 u68 68) u88 88),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2527 49),Z7275,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3456⟩,⟨⟨Z541,(R Z4989 u12 12),Z541,Z541⟩,⟨Z1765,Z6214,Z1765,Z1765⟩,⟨Z2768,(R (R (R Z7666 u64 64) u88 88) u104 104),Z2768,Z2768⟩,Z3716⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),Z5472,(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),(R Z6466 u88 88),(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨Z2893,(R Z7852 u64 64),Z2893,Z2893⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨Z1311,(R Z5700 u48 48),Z1311,Z1311⟩,⟨(R u109 Z2316 109),Z6678,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3182 u64 64),(R Z4547 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1362,(R (R Z5746 u32 32) u48 48),Z1362,Z1362⟩,⟨(R u109 Z2358 109),(R (R Z6848 u68 68) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3259⟩,⟨⟨(R Z295 u78 78),(R (R Z4871 u8 8) u48 48),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1507 29),(R (R Z6026 u64 64) u68 68),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2588 49),(R Z7501 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5016 u12 12) u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1836,(R Z6356 u88 88),Z1836,Z1836⟩,⟨Z2805,(R Z7731 u64 64),Z2805,Z2805⟩,Z3818⟩,⟨⟨Z1140,Z5550,Z1140,Z1140⟩,⟨Z2210,Z6528,Z2210,Z2210⟩,(R (R Z2998 u106 106) u124 124),Z4334⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4744 u8 8) u12 12) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1396,Z5788,Z1396,Z1396⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6871 u68 68),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4900 u8 8),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u29 Z1568 29),Z6082,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u60 Z2645 60),(R Z7541 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3581⟩,⟨⟨(R u84 Z920 84),(R Z5043 u12 12),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1924,Z6396,Z1924,Z1924⟩,⟨(R u103 Z2830 103),(R Z7803 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3876⟩,⟨⟨Z1170,Z5613,Z1170,Z1170⟩,⟨Z2238,(R Z6604 u104 104),Z2238,Z2238⟩,(R Z3048 u124 124),(R Z4426 u32 32)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4812 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1441 84),Z5871,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2510 113),(R Z7011 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨Z499,(R Z4970 u12 12),Z499,Z499⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6154,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2734,(R Z7631 u64 64),Z2734,Z2734⟩,Z3674⟩,⟨⟨(R u84 Z971 84),Z5439,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z2020 103),Z6436,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2861 u64 64),Z7833,(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4033 u8 8)⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R Z5658 u32 32) u48 48),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6652 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R (R u60 Z3077 60) u64 64),(R Z4513 u32 32)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4845 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1487 93),(R Z5994 u68 68),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2550 113),(R Z7308 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3463⟩,⟨⟨Z548,(R (R Z4995 u12 12) u106 106),Z548,Z548⟩,⟨Z1789,Z6240,Z1789,Z1789⟩,⟨Z2773,(R Z7674 u88 88),Z2773,Z2773⟩,Z3729⟩,⟨⟨(R u93 Z1076 93),(R (R Z5489 u48 48) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z2090 45),(R Z6474 u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u113 Z2933 113),(R (R Z4094 u12 12) u106 106)⟩,⟨⟨Z1327,(R (R Z5710 u32 32) u106 106),Z1327,Z1327⟩,⟨(R u109 Z2320 109),Z6684,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3197,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4707 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1369,(R (R Z5769 u48 48) u106 106),Z1369,Z1369⟩,⟨(R u45 Z2394 45),(R Z6853 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3292⟩,⟨⟨Z300,(R (R Z4883 u8 8) u106 106),Z300,Z300⟩,⟨(R u93 Z1527 93),Z6038,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2602 113),(R Z7506 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3545⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z5022 u12 12) u106 106),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1844 u34 34),(R Z6372 u104 104),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R Z2811 u39 39),(R Z7773 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3827⟩,⟨⟨(R Z1145 u88 88),(R Z5577 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2218,Z6578,Z2218,Z2218⟩,(R u60 Z3005 60),Z4354⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4749 u8 8) u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1404,(R Z5809 u48 48),Z1404,Z1404⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6883 u64 64) u68 68),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3318⟩,⟨⟨Z406,(R Z4956 u12 12),Z406,Z406⟩,⟨(R u93 Z1583 93),Z6092,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u84 Z2667 84),(R (R Z7545 u64 64) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3594⟩,⟨⟨(R u84 Z924 84),(R (R Z5049 u12 12) u48 48),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1947 u34 34),(R Z6404 u88 88),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2835,(R (R Z7807 u64 64) u104 104),Z2835,Z2835⟩,Z3880⟩,⟨⟨Z1187,Z5621,Z1187,Z1187⟩,⟨Z2242,(R Z6612 u104 104),Z2242,Z2242⟩,(R u60 Z3055 60),(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4827 u8 8) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1447 84),(R Z5958 u68 68),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2515 113),(R Z7083 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4975 u12 12),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u98 Z1751 98),Z6182,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2749,(R Z7641 u88 88),Z2749,Z2749⟩,Z3691⟩,⟨⟨(R u84 Z1019 84),(R Z5449 u48 48),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6446 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2868,(R Z7841 u64 64),Z2868,Z2868⟩,(R Z4046 u8 8)⟩,⟨⟨(R u93 Z1281 93),Z5668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2299 45),Z6660,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4526 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R (R Z4852 u8 8) u32 32) u106 106),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1491 93),(R Z6002 u68 68),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z7342 u64 64) u88 88),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3491⟩,⟨⟨(R Z561 u79 79),(R Z5000 u12 12),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1800,(R Z6248 u88 88),Z1800,Z1800⟩,⟨Z2777,(R (R Z7681 u64 64) u88 88),Z2777,Z2777⟩,Z3739⟩,⟨⟨Z1091,(R Z5502 u48 48),Z1091,Z1091⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6482 u88 88),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2946,(R Z4106 u12 12)⟩,⟨⟨Z1347,(R Z5715 u32 32),Z1347,Z1347⟩,⟨(R u109 Z2324 109),Z6696,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3207,(R Z4595 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4655 u48 48) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1354,(R (R Z5734 u32 32) u106 106),Z1354,Z1354⟩,⟨(R u45 Z2334 45),(R Z6712 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z276,(R (R Z4858 u8 8) u32 32),Z276,Z276⟩,⟨(R u93 Z1496 93),(R Z6012 u68 68),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2575,Z7390,Z2575,Z2575⟩,Z3503⟩,⟨⟨Z607,(R (R Z5006 u12 12) u32 32),Z607,Z607⟩,⟨Z1823,Z6274,Z1823,Z1823⟩,⟨Z2783,(R Z7706 u104 104),Z2783,Z2783⟩,Z3774⟩,⟨⟨Z1108,Z5531,Z1108,Z1108⟩,⟨(R Z2160 u34 34),(R (R Z6492 u64 64) u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z2979,Z4314⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4736 u8 8) u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1383,Z5777,Z1383,Z1383⟩,⟨(R u109 Z2411 109),(R (R Z6858 u68 68) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3300⟩,⟨⟨Z332,(R Z4890 u8 8),Z332,Z332⟩,⟨(R u93 Z1535 93),Z6058,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2613 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5028 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6382,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u103 Z2819 103),Z7784,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3860⟩,⟨⟨Z1154,(R Z5598 u32 32),Z1154,Z1154⟩,⟨Z2225,Z6588,Z2225,Z2225⟩,Z3038,Z4375⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4802 u8 8) u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1410,(R Z5853 u48 48),Z1410,Z1410⟩,⟨(R u49 Z2495 49),(R Z6973 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3335⟩,⟨⟨(R u65 Z452 65),(R Z4962 u12 12),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1645,(R Z6122 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2708 113),(R Z7565 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3644⟩,⟨⟨Z936,Z5418,Z936,Z936⟩,⟨(R u98 Z1967 98),Z6422,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2846,(R (R Z7816 u64 64) u104 104),Z2846,Z2846⟩,Z3885⟩,⟨⟨(R Z1196 u88 88),Z5639,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z6628 u64 64) u104 104),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u60 Z3066 60),Z4475⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4833 u8 8) u48 48),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1470 29),(R Z5976 u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2523 49),(R Z7235 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3452⟩,⟨⟨(R u15 Z530 15),(R Z4985 u12 12),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6206,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2762,(R (R Z7661 u88 88) u104 104),Z2762,Z2762⟩,Z3710⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z5468 u48 48),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),(R Z6460 u88 88),(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7848 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R Z4071 u12 12)⟩,⟨⟨Z1304,(R Z5693 u48 48),Z1304,Z1304⟩,⟨(R u109 Z2313 109),(R Z6672 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3179 u64 64),(R (R Z4535 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4671 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1358,(R Z5741 u32 32),Z1358,Z1358⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6798 u68 68) u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3243⟩,⟨⟨Z289,(R Z4866 u8 8),Z289,Z289⟩,⟨Z1500,(R Z6020 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2579 49),(R Z7397 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3528⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5011 u12 12) u32 32),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1827,Z6350,Z1827,Z1827⟩,⟨Z2787,Z7725,Z2787,Z2787⟩,Z3800⟩,⟨⟨Z1117,Z5545,Z1117,Z1117⟩,⟨Z2197,Z6514,Z2197,Z2197⟩,(R (R Z2995 u106 106) u124 124),(R Z4326 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4740 u8 8) u12 12) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1391,(R Z5782 u48 48),Z1391,Z1391⟩,⟨Z2467,(R Z6863 u68 68),Z2467,Z2467⟩,Z3310⟩,⟨⟨(R u103 Z345 103),(R (R Z4896 u8 8) u48 48),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6074,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2617 113),(R Z7538 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3572⟩,⟨⟨(R Z905 u20 20),(R (R Z5040 u12 12) u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u109 Z1906 109),Z6390,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2827 103),Z7789,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3873⟩,⟨⟨Z1165,Z5608,Z1165,Z1165⟩,⟨Z2235,(R Z6598 u64 64),Z2235,Z2235⟩,Z3044,Z4406⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4808 u8 8) u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u60 Z1417 60),(R Z5864 u48 48),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2506 113),Z7004,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨(R u14 Z477 14),(R Z4967 u12 12),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6140 u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2720 113),Z7625,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3653⟩,⟨⟨(R u84 Z967 84),Z5433,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z2015 103),Z6430,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2853,Z7825,Z2853,Z2853⟩,(R Z4002 u8 8)⟩,⟨⟨Z1205,Z5648,Z1205,Z1205⟩,⟨Z2286,Z6638,Z2286,Z2286⟩,(R (R u60 Z3073 60) u64 64),Z4506⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z4840 u8 8),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1484 93),(R (R Z5984 u68 68) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2529 49),Z7281,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3458⟩,⟨⟨Z542,(R Z4990 u12 12),Z542,Z542⟩,⟨Z1773,Z6218,Z1773,Z1773⟩,⟨Z2769,(R Z7668 u88 88),Z2769,Z2769⟩,Z3718⟩,⟨⟨Z1042,(R Z5474 u106 106),Z1042,Z1042⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z6468 u88 88),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R u113 Z2921 113),(R (R Z4079 u12 12) u32 32)⟩,⟨⟨Z1315,(R Z5701 u48 48),Z1315,Z1315⟩,⟨(R u109 Z2317 109),Z6680,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3183,(R Z4550 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4694 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1363,(R Z5748 u32 32),Z1363,Z1363⟩,⟨(R u109 Z2363 109),(R Z6849 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3260⟩,⟨⟨(R Z297 u78 78),(R Z4872 u8 8),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z6028 u64 64) u68 68),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2589 49),(R Z7503 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3538⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z5017 u12 12),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1837,Z6366,Z1837,Z1837⟩,⟨(R Z2808 u39 39),(R Z7769 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3823⟩,⟨⟨(R Z1142 u88 88),(R Z5554 u48 48),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2211,(R Z6532 u64 64),Z2211,Z2211⟩,Z2999,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4745 u8 8) u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1400,(R (R Z5797 u48 48) u106 106),Z1400,Z1400⟩,⟨(R Z2484 u80 80),(R Z6872 u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4952 u12 12),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6084,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2651 u20 20),(R Z7542 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3589⟩,⟨⟨(R u84 Z921 84),(R Z5045 u12 12),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1940,(R Z6398 u64 64),Z1940,Z1940⟩,⟨Z2831,(R Z7804 u104 104),Z2831,Z2831⟩,Z3877⟩,⟨⟨Z1172,Z5615,Z1172,Z1172⟩,⟨Z2239,(R Z6606 u104 104),Z2239,Z2239⟩,(R Z3049 u124 124),(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4816 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1442,Z5935,Z1442,Z1442⟩,⟨(R u113 Z2511 113),Z7017,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨(R Z506 u78 78),(R (R Z4972 u12 12) u106 106),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2737,(R Z7638 u88 88),Z2737,Z2737⟩,Z3675⟩,⟨⟨Z979,Z5441,Z979,Z979⟩,⟨(R u103 Z2021 103),Z6438,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2865 u64 64),Z7835,(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4034 u8 8)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R Z5659 u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6654,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R (R u60 Z3078 60) u64 64),(R Z4514 u32 32)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4848 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1488 93),(R Z5996 u68 68),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7312 u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3465⟩,⟨⟨Z554,(R Z4996 u12 12),Z554,Z554⟩,⟨(R Z1791 u39 39),Z6242,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2774,(R (R Z7677 u64 64) u88 88),Z2774,Z2774⟩,Z3733⟩,⟨⟨(R u93 Z1077 93),(R Z5494 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),(R Z6476 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2934 113),(R (R Z4095 u12 12) u106 106)⟩,⟨⟨Z1329,(R Z5711 u32 32),Z1329,Z1329⟩,⟨(R u109 Z2321 109),Z6690,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3199,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1370,(R Z5770 u106 106),Z1370,Z1370⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6854 u68 68),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3293⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4884 u8 8) u48 48) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1528 93),Z6046,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2603 113),(R Z7507 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5023 u12 12),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1846 98),Z6374,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2812 u39 39),(R Z7774 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3829⟩,⟨⟨(R Z1147 u88 88),(R Z5579 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,(R u60 Z3006 60),Z4362⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4750 u8 8) u12 12),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1406,(R Z5810 u48 48),Z1406,Z1406⟩,⟨(R u49 Z2490 49),(R Z6947 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3319⟩,⟨⟨(R u1 Z408 1),(R Z4957 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1590 93),Z6094,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u84 Z2670 84),Z7547,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3596⟩,⟨⟨(R u84 Z925 84),(R (R Z5050 u12 12) u48 48),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1949 u34 34),Z6414,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2840,(R Z7808 u104 104),Z2840,Z2840⟩,Z3881⟩,⟨⟨Z1190,Z5623,Z1190,Z1190⟩,⟨Z2244,(R Z6614 u104 104),Z2244,Z2244⟩,(R u60 Z3056 60),Z4454⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4828 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1450 84),(R Z5962 u68 68),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2517 113),(R Z7087 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3385⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R Z4977 u12 12),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u98 Z1754 98),Z6184,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2750,(R (R Z7642 u64 64) u88 88),Z2750,Z2750⟩,Z3694⟩,⟨⟨(R u84 Z1024 84),(R Z5454 u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6448 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2871,(R Z7842 u64 64),Z2871,Z2871⟩,(R Z4047 u8 8)⟩,⟨⟨(R u93 Z1286 93),Z5670,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2302 45),Z6662,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z4527 u32 32) u106 106)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z4853 u8 8) u32 32),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1492 93),(R Z6004 u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2555 113),(R Z7371 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩,⟨⟨(R Z563 u79 79),(R Z5001 u12 12),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u103 Z1808 103),Z6258,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2778,(R (R Z7684 u64 64) u88 88),Z2778,Z2778⟩,Z3756⟩,⟨⟨Z1095,(R Z5516 u48 48),Z1095,Z1095⟩,⟨Z2152,(R Z6484 u88 88),Z2152,Z2152⟩,(R u60 Z2958 60),(R Z4114 u12 12)⟩,⟨⟨Z1348,(R Z5716 u32 32),Z1348,Z1348⟩,⟨(R u109 Z2325 109),(R Z6698 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3208,Z4599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4659 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1355,(R (R Z5736 u32 32) u106 106),Z1355,Z1355⟩,⟨(R u45 Z2335 45),(R Z6722 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z277,(R Z4862 u8 8),Z277,Z277⟩,⟨(R u93 Z1497 93),(R Z6014 u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2576 49),Z7393,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3505⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z5007 u12 12) u32 32) u48 48),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1824,Z6278,Z1824,Z1824⟩,⟨Z2784,(R Z7707 u104 104),Z2784,Z2784⟩,Z3793⟩,⟨⟨Z1111,(R Z5532 u32 32),Z1111,Z1111⟩,⟨(R Z2161 u34 34),Z6500,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z2990,Z4318⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4737 u8 8) u12 12),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1384,Z5778,Z1384,Z1384⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6860 u68 68) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3304⟩,⟨⟨(R u103 Z333 103),(R Z4892 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1552 u78 78),Z6066,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2614 113),(R Z7514 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5036 u12 12) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨(R u103 Z2821 103),Z7785,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3861⟩,⟨⟨Z1155,(R (R Z5603 u32 32) u48 48),Z1155,Z1155⟩,⟨Z2229,Z6592,Z2229,Z2229⟩,Z3041,(R Z4378 u32 32)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4803 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1411,(R Z5855 u48 48),Z1411,Z1411⟩,⟨(R u49 Z2497 49),(R (R Z6974 u88 88) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3337⟩,⟨⟨Z455,(R Z4964 u12 12),Z455,Z455⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6124 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2713 113),(R Z7575 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3645⟩,⟨⟨(R Z957 u20 20),Z5421,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u98 Z1968 98),Z6424,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2847,(R (R Z7817 u64 64) u104 104),Z2847,Z2847⟩,Z3886⟩,⟨⟨(R Z1197 u88 88),(R Z5643 u48 48),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2273,Z6632,Z2273,Z2273⟩,(R u60 Z3067 60),Z4490⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4836 u8 8),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1473 29),(R Z5978 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2524 49),(R Z7266 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3454⟩,⟨⟨(R u15 Z531 15),(R (R Z4986 u12 12) u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z6210,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2763,(R (R Z7662 u88 88) u104 104),Z2763,Z2763⟩,Z3713⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z5469,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6462 u88 88) u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7849,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R Z4074 u12 12)⟩,⟨⟨Z1307,Z5694,Z1307,Z1307⟩,⟨(R u109 Z2314 109),Z6674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3180 u64 64),(R Z4539 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4679,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1359,(R (R Z5743 u32 32) u48 48),Z1359,Z1359⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6823 u68 68) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3255⟩,⟨⟨Z292,(R Z4867 u8 8),Z292,Z292⟩,⟨(R u29 Z1505 29),(R Z6022 u68 68),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2586 49),(R Z7489 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3531⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z5012 u12 12),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1828,Z6352,Z1828,Z1828⟩,⟨Z2789,(R Z7726 u64 64),Z2789,Z2789⟩,Z3811⟩,⟨⟨Z1119,(R Z5546 u48 48),Z1119,Z1119⟩,⟨Z2198,Z6522,Z2198,Z2198⟩,(R (R Z2996 u106 106) u124 124),Z4330⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4741 u8 8) u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1394,Z5784,Z1394,Z1394⟩,⟨Z2473,(R Z6864 u68 68),Z2473,Z2473⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z347 u79 79),(R (R Z4897 u8 8) u48 48),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u29 Z1566 29),Z6078,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2628,(R Z7539 u104 104),Z2628,Z2628⟩,Z3574⟩,⟨⟨(R Z906 u20 20),(R (R Z5041 u12 12) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6392,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2828,(R Z7797 u104 104),Z2828,Z2828⟩,Z3874⟩,⟨⟨Z1167,(R Z5610 u106 106),Z1167,Z1167⟩,⟨Z2236,(R Z6600 u64 64),Z2236,Z2236⟩,(R Z3046 u124 124),Z4418⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4809 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),(R Z5865 u48 48),(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u113 Z2507 113),(R Z7008 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3353⟩,⟨⟨(R u14 Z478 14),(R (R Z4968 u12 12) u32 32),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6146,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2726 113),(R Z7626 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3654⟩,⟨⟨(R u84 Z968 84),Z5434,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z2016 103),Z6432,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2856,(R Z7831 u64 64),Z2856,Z2856⟩,(R (R Z4006 u8 8) u32 32)⟩,⟨⟨(R (R (R Z1222 u8 8) u20 20) u32 32),Z5649,(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6640,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R (R u60 Z3074 60) u64 64),Z4510⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4843 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),(R Z5986 u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),Z7285,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3460⟩,⟨⟨Z546,(R (R Z4991 u12 12) u32 32),Z546,Z546⟩,⟨(R Z1787 u39 39),Z6220,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,(R (R Z7672 u64 64) u88 88),Z2771,Z2771⟩,Z3719⟩,⟨⟨(R u29 Z1044 29),(R Z5476 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,(R Z6470 u88 88),Z2083,Z2083⟩,(R u113 Z2927 113),(R Z4081 u12 12)⟩,⟨⟨Z1321,Z5704,Z1321,Z1321⟩,⟨(R u109 Z2318 109),Z6682,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3195,(R Z4551 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4703 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1364,(R Z5752 u32 32),Z1364,Z1364⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6850 u68 68),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3261⟩,⟨⟨(R Z298 u78 78),(R Z4874 u8 8),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1509 29),Z6030,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2590 49),(R (R Z7504 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3540⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5019 u12 12),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1838,Z6368,Z1838,Z1838⟩,⟨Z2809,(R Z7770 u104 104),Z2809,Z2809⟩,Z3825⟩,⟨⟨(R Z1143 u88 88),(R (R Z5567 u48 48) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2212,(R Z6570 u104 104),Z2212,Z2212⟩,(R u60 Z3000 60),(R Z4349 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4746 u8 8) u12 12) u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1401,(R Z5802 u48 48),Z1401,Z1401⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6873 u64 64) u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R Z3316 u124 124)⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4953 u12 12),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1580 93),Z6086,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u84 Z2661 84),(R Z7543 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3591⟩,⟨⟨(R u84 Z922 84),(R Z5046 u12 12),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1945 u34 34),(R Z6400 u64 64),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u103 Z2832 103),(R Z7805 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3878⟩,⟨⟨Z1174,Z5616,Z1174,Z1174⟩,⟨Z2240,(R Z6608 u104 104),Z2240,Z2240⟩,(R Z3050 u124 124),Z4447⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4820 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1444 84),(R Z5954 u68 68),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2512 113),Z7029,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4973 u12 12),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2746,(R Z7639 u88 88),Z2746,Z2746⟩,Z3677⟩,⟨⟨Z988,Z5442,Z988,Z988⟩,⟨(R u103 Z2022 103),Z6440,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2866 u64 64),(R Z7836 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4035 u8 8)⟩,⟨⟨Z1254,(R Z5661 u32 32),Z1254,Z1254⟩,⟨(R u45 Z2297 45),Z6656,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4515 u32 32)⟩⟩,⟨⟨⟨Z244,(R (R Z4849 u8 8) u32 32),Z244,Z244⟩,⟨(R u93 Z1489 93),(R (R Z5998 u68 68) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),(R Z7340 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3488⟩,⟨⟨(R Z559 u79 79),(R (R Z4997 u12 12) u48 48),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u103 Z1796 103),Z6244,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2775,(R Z7678 u88 88),Z2775,Z2775⟩,Z3735⟩,⟨⟨(R u93 Z1082 93),(R Z5499 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R Z6478 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2939 113),(R Z4099 u12 12)⟩,⟨⟨Z1330,(R (R Z5712 u32 32) u48 48),Z1330,Z1330⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3205,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,(R Z5772 u106 106),Z1380,Z1380⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6855 u64 64) u68 68),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3294⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4885 u8 8) u106 106),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1530 93),Z6048,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2604 113),(R Z7508 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5024 u12 12) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1847 98),Z6376,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2815,(R (R Z7775 u64 64) u104 104),Z2815,Z2815⟩,Z3830⟩,⟨⟨Z1148,(R Z5580 u48 48),Z1148,Z1148⟩,⟨Z2220,Z6582,Z2220,Z2220⟩,(R u60 Z3009 60),Z4366⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4799 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1407,(R (R Z5843 u48 48) u106 106),Z1407,Z1407⟩,⟨(R u49 Z2491 49),Z6950,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R (R Z4959 u12 12) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1592 93),(R Z6098 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u84 Z2673 84),Z7552,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3613⟩,⟨⟨Z926,(R Z5052 u12 12),Z926,Z926⟩,⟨(R Z1950 u34 34),Z6416,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2841,(R Z7809 u104 104),Z2841,Z2841⟩,Z3882⟩,⟨⟨Z1191,(R (R Z5633 u48 48) u106 106),Z1191,Z1191⟩,⟨(R u60 Z2245 60),(R Z6616 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z3060 60),Z4462⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4829 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1451,(R Z5966 u68 68),Z1451,Z1451⟩,⟨(R u113 Z2519 113),Z7165,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3422⟩,⟨⟨Z512,(R Z4978 u12 12),Z512,Z512⟩,⟨(R u98 Z1757 98),(R Z6186 u88 88),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2754,(R Z7654 u88 88),Z2754,Z2754⟩,Z3696⟩,⟨⟨(R u84 Z1030 84),(R (R Z5459 u32 32) u48 48),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6450 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2877,Z7844,Z2877,Z2877⟩,(R Z4062 u12 12)⟩,⟨⟨(R u93 Z1287 93),Z5671,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),Z6666,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4530 u32 32)⟩⟩,⟨⟨⟨(R u14 Z265 14),(R (R (R Z4854 u8 8) u32 32) u48 48),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1493 93),(R Z6006 u68 68),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z7372 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3498⟩,⟨⟨(R Z564 u79 79),(R (R Z5002 u12 12) u32 32),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u103 Z1809 103),(R Z6262 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2780,(R Z7685 u88 88),Z2780,Z2780⟩,Z3763⟩,⟨⟨Z1096,Z5522,Z1096,Z1096⟩,⟨(R Z2157 u34 34),(R Z6486 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u60 Z2959 60),(R Z4115 u12 12)⟩,⟨⟨Z1349,(R (R Z5720 u32 32) u48 48),Z1349,Z1349⟩,⟨(R u109 Z2326 109),(R Z6700 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209,Z4615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25546 ok25546)
