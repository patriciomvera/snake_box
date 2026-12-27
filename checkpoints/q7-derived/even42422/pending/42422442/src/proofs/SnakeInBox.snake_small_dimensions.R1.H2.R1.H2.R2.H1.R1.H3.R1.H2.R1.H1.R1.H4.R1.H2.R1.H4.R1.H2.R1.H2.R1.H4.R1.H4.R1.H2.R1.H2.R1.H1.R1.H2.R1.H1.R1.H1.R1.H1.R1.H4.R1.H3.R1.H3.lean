import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 101165002326036) (lf 57349)) (node (lf 29140078370853) (lf 7822131141761518780444) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 954858784151945262) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 16375832692) (lf 15906676901) (lf 15906676901))) (node (node (lf 40134926016521) (lf 89620801503262) (lf 17181376568) (lf 40134926016521)) (node (lf 128104447402121) (lf 9298167905236374257692) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 12885491776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17248919785) (lf 1130512371275055172) (lf 17248919785) (lf 17248919785))) (node (node (lf 711647915559436422) (lf 1135012670153392192) (lf 7231952430489609371686) (lf 711647915559436422)) (node (lf 1369129474045837328) (lf 9298113863140357341214) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 119311441748167) (lf 137997836746760) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 1130538762373087342) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14429642887) (lf 756683907470262288) (lf 9076770970644182138950) (lf 14429642887)) (node (lf 4362543157) (lf 7895990184446622285868) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 1107970730014720014) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 1107960283043332104) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335435) (lf 3482023) (lf 90170020102166) (lf 1335435)) (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922748) (lf 9297978767246163886132) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 1130522264732368932) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 135253218738246) (lf 1006739467)) (node (lf 15772016811) (lf 6715389548831227346974) (lf 15772016811) (lf 15772016811)) (node (lf 129757137633420) (lf 116553870327880) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727329169461) (lf 108862053679174) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035389073414974177288) (lf 1335374) (lf 9076897053841562697766) (lf 10035389073414974177288)) (node (lf 93091568025198314593337380) (lf 94569274638376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 10403020812) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 107761266884616) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 7084333429808762830864) (lf 140753998102608) (lf 12416360585)) (node (lf 499739) (lf 864785691287486508) (lf 499739) (lf 499739)) (node (lf 53332555800657) (lf 1130533258775068692) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522871) (lf 91268860657676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 1153040261929697302) (lf 10000343173)) (node (lf 127005338427527) (lf 810733700068573212) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369543813) (lf 12080234548) (lf 15369543813) (lf 15369543813)) (node (lf 7449976939) (lf 1130512369261789222) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 1135002774548742190) (lf 17181769832) (lf 10537246859)) (node (lf 1062944631225090188) (lf 95668115193886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309199059) (lf 1135030259721961550) (lf 16309199059) (lf 16309199059)) (node (lf 13798700558169410289718) (lf 127553751547984) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10182981059645083369476) (lf 16912769148) (lf 9002983986652628320312) (lf 10182981059645083369476)) (node (lf 9002857884217955877012) (lf 819747495990444072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 6789149491433807593480) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 819734302253563920) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 11543363628) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 1044920335768289302) (lf 827459) (lf 827459)) (node (lf 3211591) (lf 90169483231246) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 107763280150566) (lf 2617368583)) (node (lf 57727112241161) (lf 9298023790048298139676) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 1135007169977581622) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 1130511270958104632) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863553039) (lf 12080144436) (lf 1153022670682914852) (lf 43433863553039)) (node (lf 1071961176664260750) (lf 7822284265248361283614) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 1130481580922486792) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852597305) (lf 1130534362850115672) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136283269) (lf 6420178585559972954128) (lf 1071964470836330564) (lf 117110136283269)) (node (lf 135802102669463) (lf 963862685006020648) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1130494775464869902) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 8560172030501967134728) (lf 3440925) (lf 3440925))) (node (node (lf 105014031999119) (lf 1008885487811280912) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107741) (lf 819750794927980590) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 13154607172) (lf 7315726437) (lf 7315726437)) (node (lf 3424599) (lf 9076536752677232869390) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3260777) (lf 127553281785876) (lf 548871)) (node (lf 88255274414894044026257412) (lf 86871887822876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 7896161322331974303790) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 16846340214) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 1134993975838007326) (lf 127556503011396) (lf 9740205152082650513412)) (node (lf 128105521160329) (lf 6420223629252828135454) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663115) (lf 1135012667535769664) (lf 1663115) (lf 1663115)) (node (lf 17181802728) (lf 1130522266879852612) (lf 17181802728) (lf 17181802728))) (node (node (lf 783713206178758790) (lf 5235081251) (lf 1153022670817132582) (lf 783713206178758790)) (node (lf 12148170899) (lf 9298167906335885885470) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1130533257969762312) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131196) (lf 8707493781512778776584) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782145171) (lf 92368640737296) (lf 9076897071433748742214) (lf 118209782145171)) (node (lf 106115288719541) (lf 810742495758942252) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826911) (lf 738675560972320788) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 8781623031379431981064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3342711) (lf 118757322850326) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 7895981168451274506268) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 7896071253637961613364) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1130533259848810532) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 1135001672419213347) (lf 15838576720) (lf 13624254603)) (node (lf 59926403964941) (lf 7822194193255813709854) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197523471) (lf 963886874261880904) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 1044943975603830854) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724123619464) (lf 1135023665269669972) (lf 8781532985775163473976) (lf 79724123619464)) (node (lf 99517816152213) (lf 783718699374067752) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 747682759690207244) (lf 6510288981) (lf 6510288981)) (node (lf 3416479) (lf 127552476479496) (lf 3416479) (lf 3416479))) (node (node (lf 101165137297544) (lf 7895990169053459496976) (lf 9076843038133824847960) (lf 101165137297544)) (node (lf 1007679) (lf 8265006130714777223212) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348688) (lf 16845553686) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 9395896332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 774708755769425936) (lf 91270471270436) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 9297969746852769595420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 1130522264866586662) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 819754099167117364) (lf 135255903092846) (lf 9731940485)) (node (lf 1433647) (lf 7822230222052832739358) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9298122900026426048596) (lf 1744981) (lf 1744981)) (node (lf 135805928259766) (lf 138004682096720) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99516339626131) (lf 6346382602065745772560) (lf 1153049060304551992) (lf 99516339626131)) (node (lf 31339772698647) (lf 9297978760649094119464) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 1130537656284774412) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 8560036922513145774088) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663780156267462668) (lf 100065222246416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 116559775957036) (lf 2056347) (lf 2056347)) (node (lf 1892581) (lf 1130537656955863062) (lf 1892581) (lf 1892581)) (node (lf 3457353) (lf 9530114062) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4765048839) (lf 810737553593761820) (lf 130853024677926) (lf 4765048839)) (node (lf 31338833158153) (lf 1134992876326420508) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 9298113876334496874550) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980484325) (lf 138001057972280) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789794823) (lf 963870381587324982) (lf 9002893903664964468772) (lf 43432789794823)) (node (lf 4362461229) (lf 105563719991326) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406036) (lf 9127813128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338862694456) (lf 1071984265065775208) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 47830836371475) (lf 711647910793822224) (lf 8560262135479863541828) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 9298113868637915480104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 891797947900542990) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 1153029265873731592) (lf 3408159) (lf 3408159))) (node (node (lf 999903581552459926) (lf 9298113855443775946768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123837) (lf 864786790799114286) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 13288562758) (lf 7852630117) (lf 7852630117)) (node (lf 3440987) (lf 7969885230639977381902) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 7305649324896429572116) (lf 1138821)) (node (lf 99517145063557) (lf 756690504137375772) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 9298122879135705120814) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454791) (lf 810740302842593320) (lf 135253084520516) (lf 92918464454791)) (node (lf 8560118005452542083208) (lf 756691603649003550) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906611397) (lf 9298113881832055013440) (lf 15906611397) (lf 15906611397)) (node (lf 16443662515) (lf 1071964473856475204) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 138549404860488) (lf 8560181054193896308774) (lf 44531361898509)) (node (lf 16308920467) (lf 6641602578033813061672) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 1130537656016338952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050849) (lf 7969633025762309292040) (lf 17249050849) (lf 17249050849))) (node (node (lf 118209782145159) (lf 7084324422609508073488) (lf 1098997064119550032) (lf 118209782145159)) (node (lf 12953526455) (lf 9297969755648862617644) (lf 12953526455) (lf 12953526455)) (node (lf 6376054863) (lf 1130504671472320532) (lf 6376054863) (lf 6376054863)) (node (lf 3375413) (lf 9076842994153359736840) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 17181098006) (lf 4630585349)) (node (lf 100617059377319) (lf 7084333436405832597532) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 98961281581108) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1130537657895387172) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 11544059948) (lf 2097232) (lf 1155085)) (node (lf 59926403915789) (lf 94568603549726) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523123217) (lf 14362001480) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135041812513980628) (lf 1130534361642156102) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 1008923975214694486) (lf 8560181064089500958776) (lf 1543675923)) (node (lf 134702591025317) (lf 7084360464600666636328) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384981) (lf 882790748511567884) (lf 14564384981) (lf 14564384981)) (node (lf 3547567) (lf 135249057988616) (lf 3547567) (lf 3547567))) (node (node (lf 118759605059720) (lf 6715425569931664982032) (lf 1153056759033544792) (lf 118759605059720)) (node (lf 1548459) (lf 954857684640268332) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942040) (lf 882790749182656534) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 134149814779916) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 819734300642795536) (lf 11006509092) (lf 13221798021)) (node (lf 31338833174565) (lf 8264961085922410414108) (lf 31338833174565) (lf 31338833174565)) (node (lf 117661100425350) (lf 123157382692916) (lf 117661100425350) (lf 117661100425350)) (node (lf 1639378441399468076) (lf 1071947981182058534) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 95118293049477) (lf 98961281540148) (lf 6789149506826970382372) (lf 95118293049477)) (node (lf 7449468943) (lf 98966650126366) (lf 7449468943) (lf 7449468943)) (node (lf 64327135043605) (lf 138552693194836) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 138005084799056) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147990677) (lf 7084252365015470014480) (lf 7969885260326791331908) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 7896071247040891846696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 698139315632504846) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 7231952413996934955016) (lf 3277077) (lf 3277077))) (node (node (lf 990895282651873428) (lf 8265006115321614434320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 9298167914032467279916) (lf 4362575917) (lf 4362575917)) (node (lf 1876131) (lf 11006861348) (lf 1876131) (lf 1876131)) (node (lf 3211601) (lf 130851414065166) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 107764488110136) (lf 13355786375)) (node (lf 7046897705) (lf 10469621788) (lf 7046897705) (lf 7046897705)) (node (lf 44535120437257) (lf 9298167919530025418806) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 1130533261190987832) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365067) (lf 13087719478) (lf 9002902910864219226148) (lf 87420906365067)) (node (lf 4362461201) (lf 1134993975838048286) (lf 4362461201) (lf 4362461201)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 1108013062084804712) (lf 2072827) (lf 2072827))) (node (node (lf 10256777044239291965446) (lf 9297870661063897497616) (lf 1044943972181082182) (lf 10256777044239291965446)) (node (lf 1515577) (lf 9298167911833444024360) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 972862741193359374) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 9002902895471056437256) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 123154966773776) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 8265006131814288850990) (lf 12684992669) (lf 12684992669)) (node (lf 7852564517) (lf 14496784472) (lf 7852564517) (lf 7852564517)) (node (lf 3375457) (lf 1107963581578215438) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1098959680724140052) (lf 1204359)) (node (lf 6641602578041397330052) (lf 9297915703657241051164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728441) (lf 138550143057966) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 1130511269615927332) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342520453) (lf 878297596391964716) (lf 127556637229126) (lf 11342520453)) (node (lf 11745468587) (lf 8264898036627138740254) (lf 11745468587) (lf 11745468587)) (node (lf 120959836651660) (lf 117660629778496) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007157) (lf 1107993270875504708) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 116553870327843) (lf 1153040263003439142) (lf 1140957193)) (node (lf 31339638464533) (lf 774711500119310376) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 698136016963354636) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 8707538817509052563464) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14563860629) (lf 9297933711458680799248) (lf 1099005860212703312) (lf 14563860629)) (node (lf 12416622761) (lf 7896026213243641315372) (lf 12416622761) (lf 12416622761)) (node (lf 15101321375) (lf 1130512368053829652) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 78074720927756) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 8560172038198548529174) (lf 2483200005)) (node (lf 127005875314855) (lf 7895990175650529263644) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 12080185396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 1130504672680280102) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86321394720907) (lf 864786796906020910) (lf 135254426697816) (lf 86321394720907)) (node (lf 130304812884133) (lf 783713201815928862) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791076880) (lf 14227767374) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9298262528114529304756) (lf 140750777180230) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220629) (lf 1135030262339436640) (lf 1098979471933440056) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8264952085320225423400) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 85221547048972) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 8560027915313891016712) (lf 3260681) (lf 3260681))) (node (node (lf 1286299) (lf 7822230214356251344912) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 954857684640317484) (lf 1564843) (lf 1564843)) (node (lf 140752589668568) (lf 85222218137622) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227973) (lf 738667310071709708) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 954842291477438480) (lf 134151425392676) (lf 1543577607)) (node (lf 2751782921) (lf 864776895597117468) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 7822284278442500816950) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484331) (lf 1107976778201088038) (lf 16980484331) (lf 16980484331))) (node (node (lf 6346382602072256233604) (lf 1008905283517022260) (lf 9002758795676143108132) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 9297978755151535980574) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 138553498501216) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815065) (lf 1044953871208480856) (lf 7986815065) (lf 7986815065))) (node (node (lf 14295670933) (lf 9297861653864642740240) (lf 1153030369411907652) (lf 14295670933)) (node (lf 101717107957927) (lf 92364211814440) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 16845488142) (lf 1826971) (lf 1826971)) (node (lf 3293463) (lf 1153022668803866632) (lf 3293463) (lf 3293463))) (node (node (lf 10551960965571011592206) (lf 954842291477479440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074909) (lf 8264952088618760306734) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 16845684774) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 7305649321597894688782) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 810734798842003486) (lf 127555697705016) (lf 11208417415)) (node (lf 92919941079177) (lf 116558702215196) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 954868679756546112) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407344877742) (lf 1130537659237564472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938927759) (lf 963875879145439267) (lf 8707908128071660404772) (lf 96217938927759)) (node (lf 4362412049) (lf 1134993975838097438) (lf 4362412049) (lf 4362412049)) (node (lf 65426780905495) (lf 1130511267736879112) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347548) (lf 1130537662727225452) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671546503) (lf 6641584550441164013584) (lf 140750776565830) (lf 10671546503)) (node (lf 35737953558569) (lf 7084333445201925619756) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 1130533258372415502) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 1044909887320621064) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 6641539521041959993372) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 954858784151896110) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 16846225512) (lf 15638241477) (lf 15638241477)) (node (lf 3490145) (lf 9076897040647423164430) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 107762072190996) (lf 90117)) (node (lf 88253503491431971867082756) (lf 7895918118056491204636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 963865983540903982) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 16846323828) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740061023700435124228) (lf 954849988058832926) (lf 108864805060676) (lf 9740061023700435124228)) (node (lf 101716168319113) (lf 123155772080156) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 954868679756595264) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15973843176) (lf 107762542051396) (lf 15973843176) (lf 15973843176))) (node (node (lf 783705509597364358) (lf 1135012667535679552) (lf 7969822193439333613606) (lf 783705509597364358)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1130522262853320712) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224719085) (lf 140753461534830) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429905047) (lf 7822176171160722800656) (lf 8781695123058330501190) (lf 14429905047)) (node (lf 3825639465) (lf 8264925065921484406828) (lf 3825639465) (lf 3825639465)) (node (lf 2072797) (lf 1130538755930636302) (lf 2072797) (lf 2072797)) (node (lf 3260711) (lf 140746615816200) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3252619) (lf 101165136543766) (lf 1335443)) (node (lf 1368103) (lf 774704902646890524) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 100067638165556) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257863) (lf 1044925283906158628) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 94568939323436) (lf 17181491270) (lf 5033287691)) (node (lf 1417261) (lf 7084324430306089467934) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 117653516173384) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576213) (lf 138001997496390) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 639043) (lf 1153055656166457382) (lf 79724190736521)) (node (lf 93091568025198314593337364) (lf 6715398561528040243240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 16845471756) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 108860778528776) (lf 3260675) (lf 3260675))) (node (node (lf 14563844233) (lf 783705504831881232) (lf 8707908156658962727000) (lf 14563844233)) (node (lf 1007677) (lf 864785691690139692) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1071941933398343700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277113) (lf 101164465455116) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 734173610343907344) (lf 8707908120375079010326) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 7822230220953321111580) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 7896161325630509187124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 91269867634726) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 11678277678) (lf 134156257230956) (lf 11610988683)) (node (lf 1062952877763674252) (lf 7084360459103108497438) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 15033172046) (lf 14295916691) (lf 14295916691)) (node (lf 135805995245751) (lf 138004279394384) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10537312403) (lf 16912449603) (lf 9076770962947600744504) (lf 10537312403)) (node (lf 9002857885867424645268) (lf 819747496393097256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007699) (lf 1071941932861472780) (lf 1007699) (lf 1007699)) (node (lf 3244301) (lf 7231871349203642138632) (lf 3244301) (lf 3244301))) (node (node (lf 10478020865789331144716) (lf 7822239221555506102288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 7896161321232462676012) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 1130531059885998102) (lf 843843) (lf 843843)) (node (lf 3227975) (lf 91268994875406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764852231) (lf 9664225296) (lf 11140726822) (lf 4764852231)) (node (lf 3825541157) (lf 105563585773596) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 12214403126) (lf 57729796874311) (lf 57729796874311)) (node (lf 2072813) (lf 891813891691561016) (lf 2072813) (lf 2072813))) (node (node (lf 25840603750411) (lf 864791188308672547) (lf 7305793448880598712356) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 7896071241543333707806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 1130484879457419272) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852466233) (lf 1130537661385048152) (lf 7852466233) (lf 7852466233))) (node (node (lf 7822230220957683957892) (lf 6641539514444890226704) (lf 1098986069003206724) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 11274928168) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 828747553117241358) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 8707745983091911983112) (lf 3490077) (lf 3490077))) (node (node (lf 122606218043535) (lf 1134986279256702992) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559221) (lf 7822239238048180518958) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 16845930564) (lf 7852597349) (lf 7852597349)) (node (lf 3490135) (lf 828740402130911246) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3309929) (lf 134150351650836) (lf 548883)) (node (lf 99517413531813) (lf 6346436651858344083484) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 8265096203806836424750) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 2097307) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152083120300038) (lf 10940039198) (lf 129755526299716) (lf 9740205152083120300038)) (node (lf 828755251310133384) (lf 6641584558137745408030) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 12885540928) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 1044942876092203076) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 10939383880) (lf 882796791798988838) (lf 1187857)) (node (lf 16308936883) (lf 123155906297886) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 1071941932593037320) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345000124) (lf 78074452492296) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985488007) (lf 6420241635954756255760) (lf 1044953867785797712) (lf 100615985488007)) (node (lf 101717107974313) (lf 810742496161595436) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338135) (lf 1130493676355878932) (lf 6510338135) (lf 6510338135)) (node (lf 3211569) (lf 1153040260990173192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3424633) (lf 127553416003606) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 9297933718055750565916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 8265006135112823734324) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 1135001675037114412) (lf 15972810832) (lf 11476787339)) (node (lf 3020201997) (lf 7895981169550786134046) (lf 3020201997) (lf 3020201997)) (node (lf 100948774286038799349235726) (lf 1135023662652096584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461493) (lf 1130531063107223622) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731948684) (lf 1135023662652096579) (lf 9002893914660080746552) (lf 9731948684)) (node (lf 103916265447589) (lf 7895990182247599030312) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 1130494775330652172) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 129751499767816) (lf 3449251) (lf 3449251))) (node (node (lf 118757323341960) (lf 8264925050528321617936) (lf 1153051261475323992) (lf 118757323341960)) (node (lf 94905178124558540946620442) (lf 9298023798844391161900) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457315920) (lf 738675561106538518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 118756651761676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 783715955024183312) (lf 101166076067876) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788191944845590572) (lf 1044926383417786406) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293082253) (lf 864790095440904244) (lf 135256305746036) (lf 95118293082253)) (node (lf 3154468903) (lf 7896017198347805163550) (lf 3154468903) (lf 3154468903)) (node (lf 64327403610181) (lf 117661971955796) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805928128694) (lf 134148203872283) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 117108525670547) (lf 6420169578360718196752) (lf 9076897063737167347768) (lf 117108525670547)) (node (lf 65424767508519) (lf 100066832859176) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 1107970729880502284) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 8707610875103090622472) (lf 3457297) (lf 3457297))) (node (node (lf 103914386137229) (lf 864770298124697616) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150015983770) (lf 8265105209906579554348) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925349) (lf 1107970730551590934) (lf 1925349) (lf 1925349)) (node (lf 3359055) (lf 118756785979406) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 864780749122306076) (lf 134151559610406) (lf 9597689991)) (node (lf 57728185999397) (lf 10469572636) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590573) (lf 1130522266074546232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 1135007169977540662) (lf 7969885242734605287460) (lf 43433863667727)) (node (lf 3154485265) (lf 86866653675550) (lf 3154485265) (lf 3154485265)) (node (lf 9002984002601856041108) (lf 738675560167014408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693417238545760312) (lf 1130534363923857512) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 47832447049751) (lf 711647911196475408) (lf 9002983993249698086980) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 116559507521576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 1130512367651176462) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 891787498379329544) (lf 3440927) (lf 3440927))) (node (node (lf 999903581552459918) (lf 116557896908816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 864786791201767470) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 16845946950) (lf 7315693637) (lf 7315693637)) (node (lf 3490139) (lf 8560181040999756775438) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 828743700665794580) (lf 1204357)) (node (lf 125906229469349) (lf 756690504540028956) (lf 125906229469349) (lf 125906229469349)) (node (lf 864796144030826654) (lf 117659421818926) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520455) (lf 1134999476013858856) (lf 17181474884) (lf 11342520455)) (node (lf 1044936279962468488) (lf 756691604051656734) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832672909) (lf 116561118134336) (lf 14832672909) (lf 14832672909)) (node (lf 16577880275) (lf 1130534361507938372) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973577) (lf 1335368) (lf 8560262118987189125158) (lf 1140973577)) (node (lf 8929043885775664726162) (lf 6715389554328785485864) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076770979996205891734) (lf 1107970729612066824) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249050817) (lf 8707502788712033533960) (lf 17249050817) (lf 17249050817))) (node (node (lf 7896026205551422750854) (lf 774698305577123856) (lf 1108004263508508752) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 98967589650476) (lf 12416639145) (lf 12416639145)) (node (lf 6376054815) (lf 882790749048438804) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 1153049057083326472) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 9076536757075279380502) (lf 1409392645)) (node (lf 96218610196615) (lf 783712101901647900) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 954862082686779444) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1107975678689460260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 11543273516) (lf 127557845188696) (lf 24740957921293)) (node (lf 95119232770189) (lf 6715398556030482104350) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412305) (lf 15033172040) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135041812513980596) (lf 1130537660177088582) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 1135024764781297750) (lf 1153030368606601272) (lf 10134659219)) (node (lf 134702591025301) (lf 810740296735686696) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 1130511268005314572) (lf 15101272279) (lf 15101272279)) (node (lf 3178761) (lf 17180983304) (lf 3178761) (lf 3178761))) (node (node (lf 118759605043336) (lf 7084360451406527102992) (lf 9076897090125446414440) (lf 118759605043336)) (node (lf 1548443) (lf 963864884029227052) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 1130511268676403222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 135249326424076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 864770297587589136) (lf 118758262374436) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 9297978754052024352796) (lf 22542605918217) (lf 22542605918217)) (node (lf 126457193447558) (lf 138550545711156) (lf 126457193447558) (lf 126457193447558)) (node (lf 16980484331) (lf 1130534359494672422) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 954862087988478004) (lf 7969741127546529169444) (lf 10537246853)) (node (lf 61026049777679) (lf 7084369466302363254814) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 9298167937122211463254) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986913385) (lf 135250333057104) (lf 7986913385) (lf 7986913385))) (node (node (lf 14295474325) (lf 702640711539064848) (lf 8560181070686570725444) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 8265006128515753967656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 698140415144149006) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 7305739390291907379208) (lf 3162391) (lf 3162391))) (node (node (lf 990895282651873420) (lf 9298023783451228373008) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 123156845821996) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 16845668388) (lf 1990887) (lf 1990887)) (node (lf 3244369) (lf 134149948997646) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 774706001822973982) (lf 108863999754296) (lf 10134610055)) (node (lf 7046766601) (lf 7896161312436369653788) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745221) (lf 123157516910646) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503516619794991923246) (lf 1071957876786708536) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96216999387275) (lf 105558351282211) (lf 8560262117887677497380) (lf 96216999387275)) (node (lf 4362444841) (lf 10603790366) (lf 4362444841) (lf 4362444841)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056435) (lf 1130538761970434152) (lf 2056435) (lf 2056435))) (node (node (lf 10671546515) (lf 86871082516496) (lf 1071965570347958342) (lf 10671546515)) (node (lf 35737953558581) (lf 123156577386536) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 1130522263255973902) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 9076689871766028861448) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 9298023799943902789678) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 14496522328) (lf 6778560549) (lf 6778560549)) (node (lf 3408225) (lf 140747018469390) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1107966880113098772) (lf 1335431)) (node (lf 8412526040113757855906) (lf 92369446043676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304824) (lf 819754093462863924) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798631) (lf 891802896575283236) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342585993) (lf 810742501865848876) (lf 129755660517446) (lf 11342585993)) (node (lf 11611234443) (lf 9297915704756752678942) (lf 11611234443) (lf 11611234443)) (node (lf 129755929673868) (lf 9298167925027583557696) (lf 129755929673868) (lf 129755929673868)) (node (lf 8389566549) (lf 1130538759554515012) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361882121) (lf 117653516173379) (lf 8707908129171172032550) (lf 44531361882121)) (node (lf 64325255864357) (lf 7895981175048344272936) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 698139315498287116) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 90169080578056) (lf 3162371) (lf 3162371))) (node (node (lf 12416376969) (lf 94567664025616) (lf 1108013059601662032) (lf 12416376969)) (node (lf 12953526441) (lf 8264961094718503436332) (lf 12953526441) (lf 12953526441)) (node (lf 14967038111) (lf 85222083919892) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 6051171644292049518604) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 891795194960723990) (lf 4630683653)) (node (lf 127004935774343) (lf 95667980976156) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953940565910645915652) (lf 954862082686828596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257833) (lf 882796796832153638) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743115) (lf 95668450951214) (lf 17181638744) (lf 95117487743115)) (node (lf 130303739076749) (lf 7822203200455068467230) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1008923970718318670) (lf 5839167571) (lf 5839167571)) (node (lf 1135041811574325428) (lf 140754334302278) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 46731190509587) (lf 1135030259721961539) (lf 1107986671322398776) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 9297969753449839362088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 137998105182220) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 8707601867903835865096) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 9297969740255699828752) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 963864884029276204) (lf 1564827) (lf 1564827)) (node (lf 140752589652184) (lf 137998776270870) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293509) (lf 9002749775282748817420) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 1008895936393117712) (lf 135250937036836) (lf 2617319431)) (node (lf 7046766631) (lf 7822284264148849655836) (lf 7046766631) (lf 7046766631)) (node (lf 48933166964805) (lf 8265006136212335362102) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 1130538757541249062) (lf 15906726061) (lf 15906726061))) (node (node (lf 1171471) (lf 1008905279020490804) (lf 1153012775078117412) (lf 1171471)) (node (lf 855780147877691534) (lf 100066161770526) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530437) (lf 698134917183275016) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986815033) (lf 1130531064315183192) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516339626117) (lf 85771570872336) (lf 972885277557784644) (lf 99516339626117)) (node (lf 105015777091751) (lf 963862685005971496) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715)) (node (lf 3326231) (lf 7305793433487435923464) (lf 3326231) (lf 3326231))) (node (node (lf 10551960982613777399830) (lf 963849490866438160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 98967723868206) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 12349300792) (lf 1925283) (lf 1925283)) (node (lf 3490133) (lf 7969732108252646506510) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355901063) (lf 864777994168983582) (lf 129754720993336) (lf 13355901063)) (node (lf 128104447402149) (lf 8265105201110486532124) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852041) (lf 963875879145504832) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960233) (lf 1130538758749208632) (lf 16040960233) (lf 16040960233))) (node (node (lf 96217938911371) (lf 963875884313002048) (lf 9003056033251550101540) (lf 96217938911371)) (node (lf 1369129474180087848) (lf 10603839518) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 103367511432038939215151174) (lf 891797947497889800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675347516) (lf 1099009161364930670) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12282224791) (lf 6715371526736136437776) (lf 8560262136579375169606) (lf 12282224791)) (node (lf 4362543159) (lf 783720897994670124) (lf 4362543159) (lf 4362543159)) (node (lf 15101304989) (lf 1071941932995690510) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 1062924286098538504) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 7084261378811794538524) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 963865983540854830) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 15838961772) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 1153055654555844622) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 9932767252) (lf 90119)) (node (lf 88255274378863047984037892) (lf 8264852999531353325596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1008901980485697582) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 16510050422) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205138888510980100) (lf 1008893184392585246) (lf 13153992772) (lf 9740205138888510980100)) (node (lf 128105521160357) (lf 138548935098396) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 963875879145553984) (lf 1663051) (lf 1663051)) (node (lf 17181819116) (lf 138001863278660) (lf 17181819116) (lf 17181819116))) (node (node (lf 783713206245908618) (lf 12886237248) (lf 8560118003799113007142) (lf 783713206245908618)) (node (lf 3691421747) (lf 8265105202209998159902) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 1044920334828765192) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664527037) (lf 1130538762775740532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985488019) (lf 8264898028930557345808) (lf 9003056051943247773766) (lf 100615985488019)) (node (lf 4362543145) (lf 95669054717996) (lf 4362543145) (lf 4362543145)) (node (lf 1810589) (lf 140747891392526) (lf 1810589) (lf 1810589)) (node (lf 3309863) (lf 8560262102494514708488) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3277175) (lf 108861718052886) (lf 1597587)) (node (lf 30239724216359) (lf 774704903049543708) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441906360) (lf 864790089736650804) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257831) (lf 1130531060825522212) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 94568939372588) (lf 14496235600) (lf 9597722763)) (node (lf 3020251149) (lf 774706002158518302) (lf 3020251149) (lf 3020251149)) (node (lf 44535523106831) (lf 138546787237960) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664576181) (lf 972886381565771846) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724123619464) (lf 963886874261880899) (lf 7305793459875714990136) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 7084333443002902364200) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973401673) (lf 738675560435449868) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 9127460872) (lf 3326211) (lf 3326211))) (node (node (lf 14564139157) (lf 783705505234534416) (lf 8781695132953935151192) (lf 14564139157)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 1130534358286712852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 107761535320076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 756694357259911184) (lf 9076843001849941131286) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 7896017197248293535772) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 8265096207105371308084) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 137999850012710) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 11677491246) (lf 135255768875116) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 810734799177547806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 16912449614) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 138004547862608) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925139) (lf 5829873768000938803216) (lf 9003056044246666379320) (lf 12147925139)) (node (lf 1499191) (lf 7896026211044618059816) (lf 1499191) (lf 1499191)) (node (lf 679963) (lf 1130534357749841932) (lf 679963) (lf 679963)) (node (lf 3162383) (lf 747672310303211528) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020038606868) (lf 8264961079325340647440) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 8265096202707324796972) (lf 1400987) (lf 1400987)) (node (lf 942147) (lf 1071941933532561430) (lf 942147) (lf 942147)) (node (lf 3293511) (lf 101164599672846) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617434119) (lf 756694358065217564) (lf 127554489745446) (lf 2617434119)) (node (lf 2751766537) (lf 85767142047772) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 963870381587415094) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484269) (lf 1130512370469748792) (lf 16980484269) (lf 16980484269))) (node (node (lf 43432789794827) (lf 864791194952532022) (lf 7969876235535350530084) (lf 43432789794827)) (node (lf 8781505959233624260750) (lf 8265006123018195828766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406084) (lf 1130485978969063432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7047159865) (lf 1130538760896692312) (lf 7047159865) (lf 7047159865))) (node (node (lf 1237015) (lf 6715326490739862650896) (lf 1107993268392165444) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7896161319033439420456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 1130504671069667342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 9002893888271801679880) (lf 3522845) (lf 3522845))) (node (node (lf 855771350710796430) (lf 9664315408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 7896026214343152943150) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 13288128539) (lf 7047258181) (lf 7047258181)) (node (lf 3359067) (lf 9002839848374808018958) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 135249863294996) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 6715371533333206204444) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 116559910174766) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 2097403) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152083120300036) (lf 10603749406) (lf 130855037943876) (lf 9740205152083120300036)) (node (lf 1044936279962468516) (lf 6715371534432717832222) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15906463941) (lf 7896161332227578953792) (lf 15906463941) (lf 15906463941)) (node (lf 7986913395) (lf 1130531062973005892) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 13086867528) (lf 9002893904764476096550) (lf 9346855575561)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 1130534357481406472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513899808129212) (lf 6789041405042750504968) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532423) (lf 6641602564839673528336) (lf 1062968266563715152) (lf 118208171532423)) (node (lf 12416639157) (lf 7896017206044386557996) (lf 12416639157) (lf 12416639157)) (node (lf 6510338127) (lf 747682760227078164) (lf 6510338127) (lf 6510338127)) (node (lf 3244337) (lf 8707908112678497615880) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 134150485868566) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 9298023803242437673012) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1130534359360454692) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 1135001672419401772) (lf 16375513168) (lf 13624270987)) (node (lf 7315234853) (lf 8264916051025648255006) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 14227767368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664330421) (lf 1130533262130511942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731948680) (lf 14228414548) (lf 1153029269094957112) (lf 9731948680)) (node (lf 134702859493557) (lf 8264925063722461151272) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 828747552983023628) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 130851011411976) (lf 3482023) (lf 3482023))) (node (node (lf 118759605059732) (lf 9297942718657935556624) (lf 9076897081329353392216) (lf 118759605059732)) (node (lf 1564861) (lf 105564659515436) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 747682760361295894) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408193) (lf 127552744914956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 810737552788455440) (lf 107763145932836) (lf 11074183301)) (node (lf 1384489) (lf 7084369465202851627036) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 117659824472116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639370194860933164) (lf 1130531060959739942) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10537279629) (lf 864790088998453300) (lf 17181868148) (lf 10537279629)) (node (lf 3154436111) (lf 8264952079822667284510) (lf 3154436111) (lf 3154436111)) (node (lf 48933972254741) (lf 9298167936022699835476) (lf 48933972254741) (lf 48933972254741)) (node (lf 1112522164304265398) (lf 134150821412944) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283283) (lf 6641530507245635469328) (lf 1153055657374416952) (lf 117110136283283)) (node (lf 65424767508503) (lf 864783492264230952) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 1130538755796418572) (lf 1810635) (lf 1810635)) (node (lf 3178773) (lf 9002758780282980319240) (lf 3178773) (lf 3178773))) (node (node (lf 846763051944411276) (lf 864770298527350800) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 9298122878036193493036) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 1130538756467507222) (lf 1990885) (lf 1990885)) (node (lf 3457359) (lf 127552879132686) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 135251071254566) (lf 10134560903)) (node (lf 57727112224777) (lf 954848888547295260) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 8265105215404137693238) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 1044936279022436408) (lf 15906676909) (lf 15906676909))) (node (node (lf 81604190059559036492267526) (lf 12215148598) (lf 8560181053094384680996) (lf 81604190059559036492267526)) (node (lf 4362461225) (lf 954849988058873886) (lf 4362461225) (lf 4362461225)) (node (lf 9003002017000365523092) (lf 1130493675550572552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024123) (lf 1099005862830047336) (lf 1024123) (lf 1024123))) (node (node (lf 10256777044239291965458) (lf 7822131135164449013776) (lf 9076843027138708570180) (lf 10256777044239291965458)) (node (lf 9076653869361651826838) (lf 8265105207707556298792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 85221681266702) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 7969885227341442498568) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140077751713934) (lf 117657408552976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 7822284274044454305838) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 1269840) (lf 7315693605) (lf 7315693605)) (node (lf 3539291) (lf 972855590743834638) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 9002893894868871446548) (lf 1335429)) (node (lf 99517413499013) (lf 7822176177757792567324) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 9298167915131978907694) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 1130504672546062372) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907717) (lf 11275624488) (lf 13288210502) (lf 9731907717)) (node (lf 1044936279962452104) (lf 7822176178857304195102) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906414733) (lf 8265105220901695832128) (lf 15906414733) (lf 15906414733)) (node (lf 16577880243) (lf 1098986071620747332) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898505) (lf 589891) (lf 9002983976757023670310) (lf 44531361898505)) (node (lf 1482805) (lf 7084324435803647606824) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 1130538755527983112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224555201) (lf 81372987424776) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10134659209) (lf 7822194185559232315408) (lf 1062977062656868432) (lf 10134659209)) (node (lf 106115288703145) (lf 7084369473998944649260) (lf 106115288703145) (lf 106115288703145)) (node (lf 6375989279) (lf 1130511268542185492) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 8781713103371979554824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 7231952421693516349462) (lf 2483134469)) (node (lf 127005338443943) (lf 783712102304301084) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953868501719538221060) (lf 963869282075738164) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 1130538757407031332) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888517) (lf 810743601377476654) (lf 130856380121176) (lf 24740957888517)) (node (lf 130303739125925) (lf 7084333437505344225310) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 16912449608) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135041812513849524) (lf 1107994370387132486) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161207443) (lf 14362632278) (lf 972878680488017976) (lf 14161207443)) (node (lf 134702859460773) (lf 7822230227550390878248) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272277) (lf 891797947766325260) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 6125057697579801018376) (lf 3211529) (lf 3211529))) (node (node (lf 237595) (lf 810727102596153360) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 1135001672419442732) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 891797948437413910) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 17181016076) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 127554355527716) (lf 1105927)) (node (lf 57727112241189) (lf 100066027552796) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 864791188845625398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941739) (lf 1098969578946330662) (lf 1941739) (lf 1941739))) (node (node (lf 11610988677) (lf 963869287243235380) (lf 8560036937906308562980) (lf 11610988677)) (node (lf 131403384971431) (lf 7896026205547059920926) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762089264516544363790356) (lf 123159664394326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913369) (lf 135248185573456) (lf 7986913369) (lf 7986913369))) (node (node (lf 12147925125) (lf 702640711941718032) (lf 9002902928456405270596) (lf 12147925125)) (node (lf 93696104703966975552176150) (lf 9298023796645367906344) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 1130485979371716622) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 828737103596027912) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 105562780467216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 138550008840236) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 11141341222) (lf 1892547) (lf 1892547)) (node (lf 3375445) (lf 135249460641806) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208351879) (lf 783715955963707422) (lf 12348686392) (lf 11208351879)) (node (lf 57728185999369) (lf 8265096193911231774748) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 138550679928886) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 1130534360702631992) (lf 16040943791) (lf 16040943791))) (node (node (lf 87420906365063) (lf 105564055650368) (lf 9002983975657512042532) (lf 87420906365063)) (node (lf 3020234769) (lf 954849988058923038) (lf 3020234769) (lf 3020234769)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056427) (lf 140753058881640) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 6346436645261274316816) (lf 1098987168514834502) (lf 12282159251)) (node (lf 31339772813353) (lf 138549740404776) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305045) (lf 1044920335231418382) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1153030365385375752) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 6198817663272125448220) (lf 417827) (lf 417827)) (node (lf 16980091037) (lf 105564793733166) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 16846094424) (lf 15906709733) (lf 15906709733)) (node (lf 3440993) (lf 8560262105793049591822) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 9076843000750429503508) (lf 1597575)) (node (lf 8412490009117514285188) (lf 6420241642551826022428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 7822239241346715402292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1130512369127571492) (lf 6912794663) (lf 6912794663))) (node (node (lf 756683911430455428) (lf 810742495423397932) (lf 130855172161606) (lf 756683911430455428)) (node (lf 15772000427) (lf 92369580261406) (lf 15772000427) (lf 15772000427)) (node (lf 129757137682572) (lf 123158187999296) (lf 129757137682572) (lf 129757137682572)) (node (lf 8389566517) (lf 140750642962500) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957261) (lf 123151745400899) (lf 9003056034351061729318) (lf 5435957261)) (node (lf 64325255864341) (lf 8264916056523206393896) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 1130484879725854732) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 91268592222216) (lf 3195139) (lf 3195139))) (node (node (lf 14563860617) (lf 6641611572038928285712) (lf 1108019656671526992) (lf 14563860617)) (node (lf 864792845495992488) (lf 9297978762848117375020) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123160269340830) (lf 137998642053140) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424567) (lf 81373255860236) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 972859988790345750) (lf 4630814725)) (node (lf 100617059360903) (lf 7084360458003596869660) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369674949) (lf 963869282075787316) (lf 15369674949) (lf 15369674949)) (node (lf 15638241449) (lf 1130511269750145062) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731940491) (lf 95668451000366) (lf 134155988795496) (lf 9731940491)) (node (lf 846771849111306380) (lf 7895990176750040891422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151123) (lf 1135024762163740750) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 118757658394704) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 15033720928) (lf 140749837041720) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 98967321215016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 972862741059141644) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 9002749773083725561864) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 98965710602256) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 1008900880974069804) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 972862741730230294) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 140746884251660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 1134996725959720976) (lf 17181212708) (lf 4764803079)) (node (lf 31338833174537) (lf 7896071240443822080028) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 9298023804341949300790) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484325) (lf 140748629696550) (lf 16980484325) (lf 16980484325))) (node (node (lf 25840603766799) (lf 1135006073083625524) (lf 8560118002699601379364) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 864777994706092062) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 1130480481410842632) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986683961) (lf 1130533263338471512) (lf 7986683961) (lf 7986683961))) (node (node (lf 117108525670533) (lf 6198817656675055681552) (lf 1044942872669454404) (lf 117108525670533)) (node (lf 101717107859607) (lf 1134999473396187176) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1130493675953225742) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 882780299124572168) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777399822) (lf 1134986279256653840) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 7084369475098456277038) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 12349038648) (lf 1990819) (lf 1990819)) (node (lf 3539285) (lf 8560027918612425900046) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13356032135) (lf 864780749256523806) (lf 134152767569976) (lf 13356032135)) (node (lf 101716168335497) (lf 9298122869240100470812) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 1008911876090298432) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936173) (lf 140754334187576) (lf 17248936173) (lf 17248936173))) (node (node (lf 96217938911367) (lf 963875879145463872) (lf 9076843009546522525732) (lf 96217938911367)) (node (lf 1369119578441187344) (lf 7896161313535881281566) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 103366625961301253300994070) (lf 1130512367248523272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020088513050675216444) (lf 1130537662861443182) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429708439) (lf 7084306408210998558736) (lf 8781623065464292442182) (lf 14429708439)) (node (lf 3825655849) (lf 783720898397323308) (lf 3825655849) (lf 3825655849)) (node (lf 1810645) (lf 1130534357884059662) (lf 1810645) (lf 1810645)) (node (lf 3162407) (lf 1071931485487497224) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 711654507863588892) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 1135002771931070510) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 15973179502) (lf 16443613413) (lf 16443613413)) (node (lf 3539297) (lf 8559964871516177481748) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 118757188632596) (lf 155655)) (node (lf 88255274414891845003001860) (lf 9297870667660967264284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 11677581358) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 16509788278) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605864921497911300) (lf 1134996726899245086) (lf 118760409858116) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 6346436652957855711262) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925323) (lf 1008911876090347584) (lf 1925323) (lf 1925323)) (node (lf 17181819112) (lf 972885282054144068) (lf 17181819112) (lf 17181819112))) (node (node (lf 783713206245908614) (lf 12885450816) (lf 9076626837863919976486) (lf 783713206245908614)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 1130531058946473992) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 76974940848136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532435) (lf 9297915697060171284496) (lf 9076843028238220197958) (lf 118208171532435)) (node (lf 11511056563710617616424) (lf 7084360466799689891884) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980353181) (lf 16845537300) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 8707836055084459556872) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3309943) (lf 10066984982) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 7822194192156302082076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 7822284277342989189172) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 1062939680268189732) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 1008900885470511148) (lf 15570108496) (lf 11476770955)) (node (lf 7315234859) (lf 774706002561171486) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806735) (lf 639048) (lf 61028331806735) (lf 61028331806735)) (node (lf 134706483601589) (lf 1130522267014070342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724123619464) (lf 1008922871206674499) (lf 882806687403638840) (lf 79724123619464)) (node (lf 134702591025331) (lf 783718698971414568) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287332425) (lf 1130493675819008012) (lf 53332287332425) (lf 53332287332425)) (node (lf 3350935) (lf 118756383326216) (lf 3350935) (lf 3350935))) (node (node (lf 14564139145) (lf 7822203192758487072784) (lf 9003056061838852423768) (lf 14564139145)) (node (lf 516123) (lf 7896071249239915102252) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 1130537656821645332) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391803) (lf 108861046964236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 774698303698001936) (lf 9076897045045469675542) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 8264952078723155656732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 116560312827956) (lf 47834058006599) (lf 47834058006599)) (node (lf 9224444023324234301610) (lf 972868789379727398) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 13087653934) (lf 17181802604) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 810734799580200990) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 8265105231896812109908) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259798) (lf 130852286480464) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 14295408787) (lf 6198808649475800924176) (lf 9076843020541638803512) (lf 14295408787)) (node (lf 31339772796951) (lf 8264961092519480180776) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608356753915930) (lf 1098963530625744908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211535) (lf 7969741112153366380552) (lf 3211535) (lf 3211535))) (node (node (lf 10478164998020038606860) (lf 9297978747454954586128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 9298113870836938735660) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1130534358420930582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342663) (lf 108861181181966) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 774708756574732316) (lf 129753513033766) (lf 4764917767)) (node (lf 7046766629) (lf 954848888547246108) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745223) (lf 12214452278) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941677) (lf 101165472284728) (lf 1941677) (lf 1941677))) (node (node (lf 25840603750407) (lf 107214598111286) (lf 8560172045895129923620) (lf 25840603750407)) (node (lf 3154485289) (lf 9298023791147809767454) (lf 3154485289) (lf 3154485289)) (node (lf 8117540287063797563540) (lf 10402988040) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862825560) (lf 1130533264412213352) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 30238650327059) (lf 7084261372214724771856) (lf 140750642348100) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 8265096200508301541416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 882790748645785614) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 9076680864566774104072) (lf 3359007) (lf 3359007))) (node (node (lf 999886538786652302) (lf 8265096187314162008080) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 13288824902) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 891790796914212878) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 17181081620) (lf 1106053)) (node (lf 125905692598437) (lf 7084306414808068325404) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 8265105211006091182126) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907719) (lf 774711505823563816) (lf 134153572876356) (lf 9731907719)) (node (lf 1044928033423917192) (lf 7084306415907579953182) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13624713357) (lf 8265096213702441074752) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 1130533261996294212) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973581) (lf 117653516124227) (lf 891803991053746214) (lf 1140973581)) (node (lf 16308953267) (lf 6420241649148895789096) (lf 16308953267) (lf 16308953267)) (node (lf 8191327264458147414166) (lf 1098963530357309448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 7305550239107557474312) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782210711) (lf 6715389541134645952528) (lf 1071975465952673872) (lf 118209782210711)) (node (lf 106115288719529) (lf 8264952087519248678956) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338079) (lf 1130494775867523092) (lf 6510338079) (lf 6510338079)) (node (lf 3309873) (lf 9003056017858387312648) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 135249997512726) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 6715398554930970476572) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 105565196386356) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1098968479434702884) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 11543085091) (lf 16509747280) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 9297933719155262193694) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 1135024762163740744) (lf 53331750412361) (lf 53331750412361)) (node (lf 134705544077493) (lf 1071965573368102982) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731932296) (lf 14227767363) (lf 891813886658396216) (lf 9731932296)) (node (lf 101716973625493) (lf 95668786282536) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509781) (lf 1130504670935449612) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 134149546344456) (lf 3514795) (lf 3514795))) (node (node (lf 972878684649324680) (lf 95667175669776) (lf 1153055659521900632) (lf 972878684649324680)) (node (lf 1548467) (lf 94563235069996) (lf 1548467) (lf 1548467)) (node (lf 141302345490649) (lf 1130504671606538262) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506497) (lf 129751768203276) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 810727102260609040) (lf 108862657576996) (lf 13221666949)) (node (lf 2751782949) (lf 7822239228152575868956) (lf 2751782949) (lf 2751782949)) (node (lf 126458200121538) (lf 9298167918430513791028) (lf 126458200121538) (lf 126458200121538)) (node (lf 1639378441399517228) (lf 1130533259983028262) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 11611021453) (lf 98966985834548) (lf 17181884534) (lf 11611021453)) (node (lf 7449468967) (lf 9297969747952281223198) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610133) (lf 123159530176596) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805122822326) (lf 134148673929296) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10537312389) (lf 6715317483540607893520) (lf 891820483728162884) (lf 10537312389)) (node (lf 65424633159703) (lf 7822284270745919422504) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 140747891376140) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 1153012773199069192) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 7822284257551779889168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 117659287601196) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 11007123492) (lf 1876163) (lf 1876163)) (node (lf 3178833) (lf 129751902421006) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 17181229094) (lf 11208302727)) (node (lf 3825541129) (lf 963856087936253980) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484269) (lf 1130531062167699512) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 12214362166) (lf 8781541981979301953572) (lf 81605370723237347941498886)) (node (lf 3154452497) (lf 963857187447832606) (lf 3154452497) (lf 3154452497)) (node (lf 9003002018649834291348) (lf 747682759421771784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007731) (lf 1130537662458789992) (lf 1007731) (lf 1007731))) (node (node (lf 10256777044238822162438) (lf 8264852992934283558928) (lf 972886377069412422) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 117659019165736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 137998239399950) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 8560181037701221892104) (lf 3522847) (lf 3522847))) (node (node (lf 303139) (lf 9298167898639304491024) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 7896071250339426730030) (lf 16980091061) (lf 16980091061)) (node (lf 7852564549) (lf 2056272) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1044913185855504398) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 9076689878363098628116) (lf 1138823)) (node (lf 125906229502117) (lf 8264898035527627112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 882795697320525860) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 783720904101576748) (lf 118760544075846) (lf 92918464454789)) (node (lf 3154485291) (lf 7895963155152276619294) (lf 3154485291) (lf 3154485291)) (node (lf 129757137682628) (lf 9298122889031309770816) (lf 129757137682628) (lf 129757137682628)) (node (lf 9224480056519836713138) (lf 1130537660042870852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435957263) (lf 1597512) (lf 9076770953051996094502) (lf 5435957263)) (node (lf 31339638579221) (lf 774711499716657192) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 140747891343368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 82472499068936) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416376981) (lf 8264916043329066860560) (lf 1071984262045827152) (lf 12416376981)) (node (lf 12953526453) (lf 819749695416352812) (lf 12953526453) (lf 12953526453)) (node (lf 15101321431) (lf 891797948303196180) (lf 15101321431) (lf 15101321431)) (node (lf 3506485) (lf 9003074032256896827400) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 8560117995003019984918) (lf 4630618117)) (node (lf 100616656707719) (lf 7822203199355556839452) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 1135006070465953844) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047028777) (lf 140748495478820) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887652990688889487364) (lf 864786790262095907) (lf 134154915053656) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 783713201413275678) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513254010252492816) (lf 1135023662652096590) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1103514964915290292) (lf 1130538759688732742) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 1044936275599687736) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7896017203845363302440) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687700) (lf 1130512367516958732) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227913) (lf 6789140484234552836104) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 810727102998806544) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 11543314476) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 1130512368188047382) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195205) (lf 7305649320498383061004) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 89619861979152) (lf 129753378816036) (lf 1006706695)) (node (lf 3825541159) (lf 864776895194464284) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 864791189248278582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 1130537658029604902) (lf 15906726061) (lf 15906726061))) (node (node (lf 11611119757) (lf 963869282075697204) (lf 8707610890496253411364) (lf 11611119757)) (node (lf 131404458746023) (lf 8264961087021922041886) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632852) (lf 138552827412566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913337) (lf 138005219033168) (lf 7986913337) (lf 7986913337))) (node (node (lf 14295408773) (lf 7822122127965194256400) (lf 9076689904751377694788) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 105564391079976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 10403037198) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 8560117987306438590472) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 79170072281104) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7896017207143898185774) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 11141079078) (lf 1892515) (lf 1892515)) (node (lf 3391829) (lf 7231862345302922264590) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 810737553727979550) (lf 118759604551736) (lf 13355835527)) (node (lf 101716168335525) (lf 9298113862040845713436) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 105558351347776) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 1098979474550980664) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387271) (lf 954868685058244672) (lf 1153040262869221412) (lf 96216999387271)) (node (lf 4362444817) (lf 963857187447881758) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295)) (node (lf 2072701) (lf 1130534364192292972) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 6420223621556246741008) (lf 1107994367903793222) (lf 14429642899)) (node (lf 3825655861) (lf 6715398563727063498796) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 1130531059349127182) (lf 1843421) (lf 1843421)) (node (lf 3260709) (lf 972852292208951304) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 6346391615862070296604) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 95662746697774) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443580645) (lf 15570526312) (lf 16443580645) (lf 16443580645)) (node (lf 3473761) (lf 1153040261392826382) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 1153055654958497812) (lf 1204363)) (node (lf 8412526037914533249156) (lf 6715389547731715719196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 8264961099116549947444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 972867689868099620) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 864785690750451747) (lf 134153707094086) (lf 1138699)) (node (lf 11745452171) (lf 6420241643651337650206) (lf 11745452171) (lf 11745452171)) (node (lf 1062970471896088716) (lf 138551351017536) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852433461) (lf 140754334285892) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957257) (lf 138546787237955) (lf 1153049059096592422) (lf 5435957257)) (node (lf 64324987297813) (lf 9297933724652820332584) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 698140415009931276) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 101164197019656) (lf 3219847) (lf 3219847))) (node (node (lf 14564139159) (lf 6715398548333900709904) (lf 140753863868496) (lf 14564139159)) (node (lf 516157) (lf 100067101294636) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 90169349013516) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 1107967979624726550) (lf 9463472261)) (node (lf 127005875364007) (lf 810733699665920028) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295801989) (lf 1008905279020580916) (lf 14295801989) (lf 14295801989)) (node (lf 128108541542568) (lf 891803996086911014) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293049483) (lf 1008901984982138926) (lf 135255500439656) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 8264925058224903012382) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430150867) (lf 14362001486) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 138003205521488) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 15033172035) (lf 8560262128882793775160) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 7084369471799921393704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 1044920335097200652) (lf 778323) (lf 778323)) (node (lf 3178765) (lf 1153011673687425032) (lf 3178765) (lf 3178765))) (node (node (lf 1269899) (lf 7084369458605781860368) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 1135001672419491884) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 1130522263792844822) (lf 876645) (lf 876645)) (node (lf 3162439) (lf 6051207674188580175886) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 1134986279256612880) (lf 101166210285606) (lf 1543626759)) (node (lf 57728185999399) (lf 8265006121918684200988) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 105565330604086) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 882806692436803640) (lf 1941733) (lf 1941733))) (node (node (lf 43432789811215) (lf 12080930868) (lf 9002839860469435924516) (lf 43432789811215)) (node (lf 1071952929991475342) (lf 864777995108745246) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307415701) (lf 698136016694919176) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852597337) (lf 1071975468972752984) (lf 7852597337) (lf 7852597337))) (node (node (lf 117110136348821) (lf 6346391609265000529936) (lf 1062957271447371844) (lf 117110136348821)) (node (lf 135802102669479) (lf 11274879016) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 747682759824424974) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 7969876220142187741192) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572064459407374) (lf 9664266256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107757) (lf 819750794525327406) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 16845832248) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359063) (lf 8781388847497343172622) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 864777994370547742) (lf 135252279214136) (lf 1122313)) (node (lf 128105521160359) (lf 117658213859356) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 1135012667535720512) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248936169) (lf 891820488761327684) (lf 17248936169) (lf 17248936169))) (node (node (lf 6420178585566483398790) (lf 1008911880586788928) (lf 1153055656032239652) (lf 6420178585566483398790)) (node (lf 1369129474180055056) (lf 8265096195010743402526) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 103367511432038939215151126) (lf 85221278613512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050138345532) (lf 1108016360619688046) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282159239) (lf 756683907067609104) (lf 9002983994349209714758) (lf 12282159239)) (node (lf 35737953542185) (lf 7822203208151649861676) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 1098963530759962638) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 1098953083654373384) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 711654508266242076) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 11677532206) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 16846274670) (lf 15906676933) (lf 15906676933)) (node (lf 3228003) (lf 90169885884436) (lf 3228003) (lf 3228003)))))))
set_option maxRecDepth 524288 in
private def p37246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb298fc5f70c7d4a660f79298a63b1ac418586b4a63307c498c531b8f021d264118748a6331844032822c889f10c4227531783e204c41a4822d262b05bc3c1875790361d5a1a1c07708a50cfe1a183af067d4c4e2ba85970b6548ee03e923aa62305f42cd8510a61f054c2c084e8a61b1414227530ba61630b41ef8b86a6170f541e783d117214c26984930b20aa09a483c530b84da09d482553099e523c7c1358f1aa01f433482e831f201d1aee0fb804904311ad635d85cd0d694c1e38885b6a60b1a7434f8c90a607181c1105301814a036297fc68f0d654bf634786030d654bee2068364901b1ea440652f982be0cf297bc0a501fd1b3e37887188d971b2c2e986ce906f0eac41b8834a5eb07e4125c62f049516ee204924e8b7316ec2a485b88f3b20b43ce52f38d921b1c1b1850ea5e30d8428741d38372074a977c5990b654bb62608696a5d7029408052e983f60a6c01352cb80ba4b2a973c34b04594b96204841aa5c7006c2ef52e18c3a11262148448a2874b8437086df22854b868a586e523594b7e214806908954b7618383caa27f1b5c36a913ea5b707e431585dea22344447b780691e91444602d805d22214b6611692d7820e1cca958c46525614b5613e862b00de091a4dcd2d513761a6c4dc52d58d3a1a7c4f444db89b64ad2969c0870ee71dcc968c8330e691e36411878ca59f18e411592cd820e200a3c4c8310f114b2608e8fb0a5634ac49648086a59710a422480870f7f1efc964c8310e654b1e00c801f02014b1676892c38da63b5a960c47d08c633f295fc29905b54af625289d6a57739e418c8da6a573134c95bc83b0fb320b43ec52b5885e4ace02284428d27177c37986930ac94ac621481f10efa1efc11686bf08954abe006877110621c6a41bc8410f491ca641b8729255b1fcc2d352ab87a6105a415c83b0dd21cae395882a886f109c21b52a990621efa953d2a720ca093c82a52a784ce096c82452a58aa2158c24c52a386962d02102c1ef04091bee37686fa8df31bb437c52a19c0a37c436c8df6a53f109c2f2846f086d4a763a18774a53742bc85386d921494a6618c85e70072081a94bc299015603fa94ad295023a043c7e452959f32045c7d452938d5a1c2a948c17d0b3607b28eac40f23a94a3e0db840501d60772946c6a90d46177a945c7f90ff61eba0f4c1bb03d14a2627f92878fc21daa942c1b50b4e133c0e2470d8b061c32212c1f7008618141988283043d108e21283ad08451c7e262802500321444287862d08a51c76006871f0e39115e03d84310a1618b422b528383f20d7413f8248a503179c102527f8862499a93ec625049149ee34783610d9949e618783caa4ef15f424e51078862188c22a5103a2061b6488352758dca1b6c88b513b860e0d9a89ad275226a44dc36c913aa4eb49d48c586dd233549d637286db23251e8e40d87a288a310c42285273885e07dc0288026a4e312fc2b2474f90661d3a40ac831102949be6be8d7b0ac91eee3f787baa4db20cc3b9526b8d1e1b32228c50708a149a63119262a4cf141c22a477b8a0a1b32393c7270ef51f8e01380af837e02ba3b3c7e30ecd49962188450a4c710c4229525b8862496a930c20d004d497e00f819282bb05743b3525d89561cb43b6525b8c62114a92cc62f0491495e0fc824a8ec715ec3b1525587e20742929c58d0ada12ac2d487cb8f96057642087f0829705740a58026a4a3051c0ab8026a49f0a6417041d18b020742926c57d09cd492e2188456a49310c43188456a46706e4919524783f218c4125474390461d0a922c3e9084148c60dc9230a48721043e5475190361d42408c8231021490634786b08f3315dc24c47318e621e6291fc6f10e1948f641987b6a47718c412452398fe21f7e42087de8f9b1d7c3f9472d8e5a1f3291bd1cb0fe548d63ef87e3908220d23f0c72b0fc11e7e3f187fb0f3d488e0dc9222a4671614918c3e703a548be3dd87ef0ef148b61f29206a37b16148de522b8f2a20b43b0522982fa06c2911c5872445489e3db8833100948960dd81bf0201488e1fa81d2a4431a741ed86fca43f1e54416883aa43b0a6416e466d853219b410782bea437172436452198dba42fa90bc6d920fd4856397883ca42702c43249206a423189c364520fa39647f2906c3e5083547f61ec91fca4170e6c20d51c1872e4702904c1fb03fa0f2a903c299058548160c181aaa4070e0461c52018de20fcc337870ea3b31bb48ec51ff80d602740088100a3fb1bb42b9869d0df947ee1fd91dca3f3478c20b51f78f5a1d7e41c875ea3eb082c1f582bca3e71eb43c9c8390f2547c628f84bb09ad47be06a8215058947b61be9076a3d704e434c84e8a3d30c1c8f3c29907d60f2a8f2c1b50ae607128f1d1cb0f5947861f681512371477e4eb80eb12d147761828352a3b70e4c0d851d98ae61bf28ebc159036547560dd817b03d1474e3018442a3a31dc4083c8310ef904160828017020d1ec639887b0a39f0e4c049817f036104ce099802683d706ec0f551cd897e13a28e5c839106d47263d591c790821d9a8e2c0b10585470e1ca91c187c6106a8dfc3eb057d46f60dc80d70ec70fc40e9472f8e5e1d8a8ddc58d0b5107460dc815303a146e60dc81d0a36f06d42b683d3038946d60db858f07fe076a2d6c487092d16ae2d685390b55) (ReplayFast.packedGroup 6 0x4dae9709349a67a4d3a991d051264601b493290531f824c5482784a5194613cc82d934916b2496412b9048a69309341409328a6470674991532ba4ca4c6a994cfc1209e4124031861d059a4a1694292e0a647414c3729054a6374154231904ea62b414c230904ea5e702e401352d9a7a218741669284a59f1c5c21152b18b3207aa92fd25f01b14a4e2bd81ce9fbf12942518fdea3f703bc98d822aa1d747ec875846321e54a163e3878704554a06138825721a949d63158246a1c7438c875845921c9438e236846121c548863a8800ca3f711e423090ec8c37186c958513f8ada4a12881c62f25e5210612e92d89073184496748338bc24f12418c069262920b693a9102904b015c9a44823885e4caa410c06926d5206e2149322900301a49c147ff8da644fa3fdc1ef25011fe63789292838b06d40e241dd836e0772380c6ed0e0108260f78208840707bc101420783de081a0e3c1b5038d07260da81c8838706d40e14435884e10d221dc42708751fbe1b991fa83bf06dc0ef41db836e076a0ecc1b703b108be0f8822e844f07c4113444b8852112a115c1f1045508a60f882288fdb1bb491046fd8dda1bf2226c42908991bfe37686fe8f6711cc99447a18f661e823b7c7b30edd1d963d987648f4f1fec3d347db8ff61fe23d4c7fb0fb51c963d487248e7b1ea439e47c58fde1f123acc7ef0eb11f2641087c88e9720843a54795905a1e52391c8390e450eae41c83aa8fcb21043f2479b90821e6a3f5c81b10491f4e41187d28e8320cc3a0471b90621c6a2e3c8010b8d1fa63ff85c68a8f1fb42a347e78fd2151a3f2c7e50a8d1e9e3f585468e471f9c2a343ab8f4e0eaa006c72300191c86390800c8e371c6c00647258e4a00329e8c61d00d21294224537f83724dfa9e7c629089d4e160319384a79b15ec97753138a5e4c4a9a7c069269d0db6218836c868710c41a1530383ee4c0a976c6f325d94b8603492e0a52306ec948470d8de21c32947c595251d4a661359298a41b1024906445180f6114293fc07b24fd1d8e0dc8762826f06f409b46978de61a5a123c1f9048d09160fc8244839b06e40e641cf8372073a0eac1b903a908860fb8220843f07dc10f421b83ee086a10ec1f70439090e0fc82428c8f1bd4323470b8de21c2a384c6f10e111c1e3788706862707f4189421983ee08620f3c1bb03cd07b60dd81ec83cb06ec0f2470f8de21c3a8ecc3e123b1496603c9258a50701e4941524780fa491a9e5c58324014f261df83b906cd0b1e0b9802685830b041d882c6a65300ec99452cf84b64b3a96ac07123d318a493142d7886214141b642d5881a47a2124c27d00de07e496a862b05aa0b5c12453c780de09f49af47878f521e1a9e2c2710c714f0e244849c849309241acc35907954f0631386c6a59f07c416792ce90534b3431c475b90521d6a92cc1f906c649629dfd3350c714ef60fc835f0c5e09129afc1f926bd4c36316930ca777134c9dcc7f30faf20e43eb53598c064d6438184c925fa4ede18a8140a653109c2f29328a75b10a49d6526b8c5e0d7c93553b580fa492221cc427087108b60f8822ca7670fbc1e553b1821a021a125c07903f20d8c12553af8bfa4d629d6c4f508954cce0f89332a757496c1b553498c224d229d4c07724954e9e2f2860b0c714e9608c8086a6bf18bc9af53a38c5e1b1a933c4310c62499a406c73d101a18e29d0c80d0e794e7e3db8088a73b4b5c041539b8f0e171c3d48800a6e301ec9b8531780ca4c5a9ccc57d09d14e5e3118453886201c422953958c464e4e218807d08a5203e419880e8e8b20c43a24819904620629c8c2af0bd64dca9c7c77d05f94e3600f8108a62b0d3c27c9315269d0bfe0f882fea71719cc3c387a9103d4e262fc935189be4d423d2c8410f4a0eaa9a4c1f104b24d22325c6410c954e1e1af86caa70b18542548448a7070d249a7527d8d1e1b2291dc1f9247513be0fc927c89d713ac2a584eea6eb01a49ba4443885e110a9c0c0ef0e921f0a9bfc581039d1e262ad85550a190bfe11582ff0efb1e243be537d8c7e4dee2e686c6a6f3101c1b283af08354dde312828126c11d4e01d84cd026210e40b787b510621d4a9bad345267a02360f8808ca6e7190432653718c4649fa9b7c5d50bae009a9b6c2c902054dae214834f26464d3c99ed33d0f89124e249848f0ac94da6312863ea6cf060c0d848298f5220a29b2c1f904914d8e31193618bf218fa973c7c50ce61fbc40e408d8c364b9a045c08b000202329afc35f04914d76213803108714d6e058812ea6a310bc9a853598d1e1c0c35853578ebe1da2968c2a107951ede96887b6a6ab07c430d834f04594d4e34786c6a6a3013c221534f83e2187411652838c4a4a0a9a6c61f0cf14d2e21785f908854b660f8834925b2022a9a4c2cd04554d1e1648108a68b10a430c84f308954d0e27886caa683003c00e860309ba110a99fd23d0f814cf63f78784a677155424b53398c4e1b4499bc5d90cf14cd69548802a6670b3c11552b3884e17bc26584388a2b10c495945138a26154c28a5331809e06a292dc07d24b54cbe298932d897e1442995c68f0c06177a994c4cd08714c9e30184dd2569474e21791d2a64b0d3c98c4fb9805e00ac7dc53238c3213e4225532190161cee04484558fde1cea1b6c62d00e211521b5c36b076e)) (q (ReplayFast.packedGroup 6 0x2702a4bc0570226020aa2dd43b0ee6022a959c03d28b648bc959413380e604caa4ac61d04554ece35b86b1060e4ecaa49d43d02324b4aa48c07527ed4e36039938d0325523e017811925a651c2a46c59b03d1522e08c808aa91318442f38638a90f01dc8f4548580624e7c959504f89a2413a826c4f1068a4132a41d23d290300c4a3353f580ea4fd2a3fc3e7083551f6024821ca8f70c6410154698c0e51a2a3cc2650be20c7c04194778ee6081aa30c04d28c151d63038051282151ce0268605066e087aa38c5e728794e4e3159392a8df101c8e0546d8c1e11ac01785e7101951ae2f3860b282a50f29d8c02b00ae4ec2a34c0510885203640680868eef1ddc10354678bca10da9dfc60b09464efaa32c051282540ce0279032a8c709ec31f541384f6504a999c6172665518614285fb28bf0cbc10f545b8636516aa2ec07b24d1516e2f88206a8b317cc21b54578c2a00ac08d84a32595191e2438646a8ab0c1c1b454538c460d0a3bbc777028151463a88782a89f021ca26d2d70455512e2fd863ea893188c31f4209862a0822a23c057270a51163df8084856f0cac15b544388c618e2a20c71b0e7f1cfc05b53bfa77e1122a1fc06b024602949b6543d806a0aac102543b807650e618c8206a86f01941a4822ca86b141c80854338fb21f9aa18c605043d50be183840d06d150b62a48510a857172493154298b920872a13c3eb240d5096067849aa39b05648e6542382ee04daa10c287008601bca09541f8bf60872a0ad26d282950762a985b2a82f00f42f994170632506e3de8727040d5066034861d2665505e2668438a82b201431c42ff80c20b3430882fe856f0adc10c54138c4a17eca08d365048e087c16a821ca81f181c10f540d87ca106c1dc82c2a817181c10e5409808608623bbc7510eed501e022809c968b0dc41b58349168950160a883ed280716148dc5401807a179c9ffc63927fb20149fdd23d086d4b3630892cc89431844130822a8937126c2a684a0a50b187403482cf09464a12995c03b26554db630e8069020e4db411553f98cce1a0a9ecc60f08c64f629fbc2d924af18ac92b53f585b249d2913d22721c54fce2078368a7e3131c34a8136a75b019c9d653eb8722106a9f1c03727b94f7e2d387230fe54f7625b87d10f9e48f495493e2a703018c9c282d127014f5e1838338a6fb18bc123536b8542177a99fc5851ffd4cae2668434a6530ec40e953238fca1d7298dc57509cd4b6603092d8a59b4b349e953158aee125a95ec64310454a062688ca8a20f053409b50e3806e4a7a827c5ef08714136116933d08954086166822a9fbb0eb41b747218e4203ba7dfc6210c7d1f8e30f863e89b73f047ee81a7034640443f184db007e4c8c828904d1f7e026c82784a52042189498f833f2579408682884a52096412412b93289f7f069c8288fd7209e1294810904b2092095c7df504da09e018c82884a520aa183c08b93d89fff0f9c8dc4fe1881607927eecfc120221f8c99193d720a13efe1a4936a8fc741443f18fbe9fb718849be47e38fc63f027eccc0302d62f827ebc28100de027260dc62126a51f8e82890110fc6068c98a47e3a022136c01f932320a21f8c0d39327067e4c6c2fc84430a6a4ddc810904f1ffe412c8249059094a0d2418e8c3f183612d41b589b70c42026c9b04f9b936e0e044e6490983f218ac9b2802710af0c3409b47e3a022215a392d28121ba096c86844db9f823e7c828932309b63e6c0d18fbf27ba40448269021014200dc9ef842700be328c484890b13ae243404a808f0fc62bac0b4904f0e361c943da87c727c53efe8088749a09e116482647218e921c827cdc4db2646414487193eb1f363f5c7df8fdb1fc23f6403384f5220e3f7482890e32655441e01b860f253e4cfc2254fe180e2441c7f08fdca7df156c24c53ed8aaa16ca9f5d01120a2136c871932327af4084827905321cb129427a8ca2a1c7438c038910727ae439423790f2a7cb16140e744db89b63f02995cfdb26463efc4e08fd909ea41449ee812b13b53f861b686d91fc14af661892bd20951f8e0f385530fc54af67ff831d20b1136e80884daa1df16640f344dba0a24f7426d812b21dd43c6098803301421c72877d2bd209d40ce27191d2a02301c493244db89b63f024e0c071220d136e98d932320a2136c047809300e201bc80881a3034e4c9c9ee93610c3e18844e0501189b601c442b4fb78c3e4d8242bd31520a119164c084af1309136e98d93772636441c02285f9088615f4217932320a240440d181a7264e136c29a812b27ba02741268fb70c3e19ec24e86450912215c2ef8027062204da7dbc33f20a24f74095904b20923edc030861d094a26dc166838105fd1f8e0f281e7076e0ee42aa81370fc5215e42b84af10b527061b5833f209641247db9033094a2702808d32b26353ede7db901121de43c408884a727c94cae828910726294c6e828932b00e24c6a9f4c489015d4f9e70d8e1d0ac94f9618e89b6a0670d241a59032a7c710dc2de8448a7c3155424c53df894a413a9eec1171f81489e91393c4a59b4b349e253d788f211b48735323a6464f5a9edd3c50bca00ec402923d08714f6622487c30fa612da9ebc19b20954cae9959050a7ab183c22453d380c20b34308822aa78b179431c53838c52492a991c19d2645) (q (ReplayFast.packedGroup 6 0xd7c9fb4d1f84e6352c719948f28d6016c02b8eff1cb257746c04d13837e06f4939842f04e6344c9d78d4f1c6e523ca35805b2bfd344e0df81bd24e609cc6898d4f1a1e38da689c4e30d1e06fc0de92730bfe09cc1d983c10e061acc19c867d1a26347c045948b023e34e268fc60b0ac615642a8855f0e6a11543a7880b0c72179c69290511b1200aca2b935927ce04c43168dab0a1649ea689c2731a8638ac687d5e728e10cce2a8855f1cbe3a5474e83331d3133ce28c95bb08661b9436f86d919e609cc68f4cf38aa2157c6798d0f1a2e344c199c5fd275e1a3c381833309cd3c0e781862b0c4e3962781ceff0c5e394268fd5bb0dca520c68f923d100a4e9c36c86df086614642a8855f2c0a1394ad784e72c023bfc7818e730d1e1c0c1995605ab765814b00c67d2c01581677f8f03275e3beaa41d4830e69580e02e844aac03522c6a74d1f84e600c43d98ddb2916346c0cb808900b2347aaffc5fd0d1e4ebc7818e5d2bfb190c96d55fb86be1b22afcd445103557de02e95f584d20222af9c25d01114dbe0de81bf26dd57c62fc9368abdf1dcc04152498a0a4922af6c059010557ae050810f016d57a602e81bf0376042416c8d2904b21874ae2480d80ba1784139846b0c1e2032af3c7792bcb1154a4555e3abc63a8423d8ea4abc711942348ebcabc310dcaefc7b7010d57760df81bb05b20422aedc741016d5766936878aabaf18c41a155d58b1e5612ae9d3a1010d5746168810f05f9573e3128246ab9b0b3c30b805b05fa1df411555cbab960b441668e50ab97158c2ac85510abe357c167926eab9306fc0dd8108ab8f38ec1668d66ab8306f40df95c0ab8b06fc0dd8109244a0b24085944eab874b5c04355c1843a07dc2e78026ab7f0ffc20b4cefab7e093c1328ceeab7f383c12c8ceaab7b56f4133825b1c1d56f6711824f1c9556ee2b18551093956e613394150ff522660de81bf1132225c01355b7837e06ec04594970216040468c47f98afe0fbc3fc54758c6201f4a3a55b58662086aad9c23107260a4aad8c159073206ba32ac6550cbe177aad7c5ff0bfa1392ad6c1fb03f20b6aad5d223008e487a0c6c187031a009aad4c3372aed569e14f82e08ca7197432985deab4b1a9435585deab47103c2cd818f03d156862e985c90d6d567e2b69580ab3b103c0bd81e4ab37166c0be81e6ab33166c0be81e8ab2f103c0c581e4ab2b198c24f559384624bec14983bf0cfe0b72ac8c56d2b021f342d3558f89661634ac6c56d2b021f342d4558b81be12cc0ee815d0b5556260ea90330935561e06981d4ab0b0774ac1c15d0b4d56061ee80b3038d55fe2c78ae8aafb45747bc845f22e155ee22c84711ea5559611882dea63b0244096470b87ea1c2a90fc5872ac943e698e8338a1af3cec87c826121ad0c9690f8324aaf3026c09755778c0a0882ab4c5872ad10b8e1c9823705150b7e17183b905bd55d60a9937eaa9b0fb4aa6557389761f92ab8c23106d555be11893c905b955b62fd8220aad715ec8f0556982a25592ab3c0cd244555961fa91b8aac703340e755618b2e14cc2d94cab8d3a1a7c6554fe581d63f92aafc193036155762b587ecaab7131409b55598812482aaabc3e9247d555603a8242aaa7115c9248366aa6b54d441d555187ae08041c18324aa9f0f7c1ee8a68aa9b05440e6554b8c020872a75c13929d5552620491c086670ccc359554780f2090aaa2c601043552e62ba94b8aa8708c416e554187ce107aa9fc713084554f630286010e1d1e4606692328a8b0c8c3c887970f4a1ea42a284d6aa7714a426b553984020c82a9bc3f503a11cc6398882eaa6b1f6426b5533847a4beaa98c6b5235d54be330952d8cae177aa95c095025d4fae20393eaaa5320fca655527871e106aa7ec3f1019607340a1814f011e026c97494fca9bf0fcca6f55258aee16caa90c0c72a41548e9fa836aaa4302ec013551f860e0cf2a8ec5550939546e3ec848509a610cc24c551989121274a8bc4992a2b17fc22155138d7e1fba3eec7310fb9544618294fb8d4253eaa87c4e90ab61272a86c0cf025d1d8e2bd87632372011c05f8143004d53ee1ed94faaa17100c2c9816b0d7e077c1a9879d8f3a1daaa84c5330b71537e2bc94deaa0f01d41705505898604daa81c7650fb9537e38894deaa031c442dc54fd8196073416182bd029e53f2a7fc59501d6077aa7ec601043d53ee191879510761bf2a7cc3e10ae653de32486fea9eb054419e54f384160ceaa78c3e5298d53be25f850ea9db1fb451f54eb8d320cf2a74c5970a6616d2a73c08f021153969f6849ca9c7056419e4c3380ea009a1a8c69b0d3a30ca165c2cb06a153860358108a9bf199491f54dd907a1f6c2d154db8cce033c16154d98ade1fb2a6bc59923a952f620894bca9ab148c2d554d38c5a113aa68c0b10c920b0aa67d1cb0fd953362b7869b0df9532e34d91d8a9931f6426954c788121082a62c5252301530e20482e0a98315ec7ff54b98b2e52e2a5fc13f039152f607c92b0a9770e6c21154b98a5e16d2a5bc0f905c152d604d8124a96718b422954b18c0a086aa57c0cb03a552b60268218a95708c416d54a98bf6086aa53c57b03a5529603d9264a947101c1c8841ea943016c234861d0f7f02243df844aa93f17cca1e52b384c64acaa4ec5fb2937010c10e54998306) (ReplayFast.packedGroup 6 0x6f40df8045004e288c45182ab1b9d288e1d983c108c61184a8a8e231db2137426f82ab1dda367c1a0831f11351f4633d95ba8ee70f141dd8fb88667158c2a8842f093102de0fb8043004d00de1e283bb037e06eca3680b719fe3a849c087731d8e00dc16e8e4302120b3c0948d6d0952269201bc0b719fe51b4750805d006e4e0469c83331a0a0f140de83b3037e07e43e88a23057a41441558d4b04fe399c6d58d31004e10bc741845f19ed34c602e8d31009e117c7414dab9cce366caf7947a9a9741441558ea10fa218942ac855f1a964a0c9af85171b723b4c27c8b1a9a97414415583b30782399c98f8ecd0676350e18d8b109a630aac04394930e6a17cc9368e8328f64e72511c33328da34143128773078a0eec13d82471cee0b823e8c05d037a06fc126826504de4144733927325064d7c7418db91da6117cafc478b84b218749654037837a06fc66d92731a15001622c8037096e4f8c3e880052bb502de05b878a8f1f0e64145478ba8da0ccc6828d172b751dceadd833328da19ec68240b7ab760ccca368d050ac606f42ac85510abe06fc9c0877308ca11c469a8e7f24e64f9c13282ab016e1e2c33d8eae8f1706fc0dd95d105fa4d1c6b440b780561e2c3c787410107115405b800501051dce9c095bb066651b468281bd037e1dcc69a805d1446099469292731a1634c433d93dd0946350a511c05d037a06fc5118d2524e6342c69880870e6a1cdc91e87d3086e384c2de8d4325961294af48d1894470174add802f010e1cdc3e98e130cf6350a3b9c5630aa212646a58dab04ca0ecc1e281ff057a2c5c21783b3078a07fc15e9381037a06fc3b98027025e21223b9c3b3078a07fc15e826500564e04a3681b9009e10fc4c98a23176204a47198d97027e022c3b982029c67099401581bf03760174a2b9493010e16f439a926d04060424ae2813f1b1a368c11893f69b5700ac9c0833328da3414add85630ab215442af8d1327ce0174719826f288a36aa719d45728e1384e25184b69a9700ac199946d1a0a158c0de8551037e0aaca4187332552523c6a58dab8ac615642a8855f27ce384c02e95af04fe4a0c9af8dab103638caad7c05d19de56baa47c2ab2b760ccca368d0504de523ca2b8d1328e156be70793d10c3a57146ad548f8556158c0de8551037e352c70d5483a7020ccca368d052906017402d80591c7e36d49418e6304de022aa41c02b27020212a38c67b1c5534162b181bd0aa206fc69f8d050556520a682cd3f1a0a3b0475493810ac606f42a881bf28e2520e6a58e22886b1edc21a547180ba119401581bf03760994a2b808729263ba439a85bd0e8257ac6ba95c502120b64725546d866649a46fb4e87a8da3a1c2388ebca8db11d423d8e82a75f3efc2884d178d02345a9cec04f1b354d6672184711c754a7602d939d2665499e76384711d2139b61378e6ca3a334a47288e3f1b12357a7dcc2dd2b91342e01580311a6133ee30a92ca99ef17cca494ceba53a02da66fd1d12665336e017802b1a490cce6858333037a06fc67b92731f72336c6758cff055600d4133947108c61dd467d8743290e57ac66f4fb9837e06f41998cf724e6342c139847d08d634e47dc90511d4251c4a4387791ada1154a4b4d0b866606f40df8d0b24e633de67b847708fa3a0a67bccff08de33da685c333037e06ec9338cdb1a1633ac67f82ab04ce51c408e87750f1a574417e8cdf059204bc07f526788fe09cc23e846b27023af469c8fb91d8e414475082ab28e21dd43bc878d08aa0bf41678e4324ce4926af68db89dbf3b7c9d38e869d3b015c02c8d7124fe354a68fd23d28cd343e298924a8667339c13983332b7606fc0dd93811a3e00ac6878d131d3a183c02e927b2596414425184a51c56356cae2810905b2383a74ec2730c6a158c2ac85510abe4f9ca47946b00b6015c02c8eaf1c7e35a46da93f527ee0d7414a4e1f9cfe49ec70b4d138ac606f42a881bf1a95343e67395bb0666347c2b181bd0aa206fc6878d131c3e352e93984989a2709cca47946b00b6015c76f8e472bba35c2687d5bb0666339c68f8d0f1b9e56ec67383331a3e352c9c0802b04e606f40df92731a263a4474e8db100b257b43998107266638ec0df81bd24e6339c9c0827324923a6436d8e5f04ee04bc4bf4e9d837a0eec1e081bb033e141caa981929a2709cc68995e51015344e9d393c50c1218346898efe9a97343c218802b04e606f40df86430cfa18a4a45873508aa48f44058e3703ee18049398d4b0bbe3a7487193c5209e1834766868f1da5352e0de81bf03ee49cc013804d1b36438c6c94d0f84e6343a68fd38104e634f49ac8d4b1a4a179c01795b708aa202c31c860b0c1a350c68f85052705352e1399359086206f40df81f70c0249cc0138d310052013468d95b70e6a115491e880b209e4e9c9e28d471a86183430886431a9634a434792daa6b306f40df8d3526b2183c02e92731a6200c4ae993c4a703047c08c8d38a6b3349469a927b80ba51b2935c08700ba379a73bc12f244938be03488389b1302840878d4f89524e02689c505249533ce133947086bf14149354333ab7606f40df8cf30666336c67b927319d6099ca358d0b0cfa345a199c2730a3256ec0de81bf0dca1b7c36c833324e6347c6898d471cee38bca47946b00b6015c77d8e551afe)))) (q (q (ReplayFast.packedGroup 6 0x183c23580b71a32345c39992a90892129469c455188d602dc2a8802b1a3234a496c8d388aa300dc23580551b3e02dc6fd85630ab215442af80870e66041c69f8d5f266649bc33e8d849a7f11ac01b80551b3e02dc0438733020e183c05b846b259612949e98e4299ef37ec6ba8d3f1d823624774867d1de908ee076803700aa367c05b8cdb1d6a021c39a926d04763aa43dd87fb1c3508ee71b8d9f016e336c0768eb50476183c96580b724f633dc828423b806e01fc147823b00f2367c02a80b719b637ec0768eb5010e1ccc954873524da006c7118d3f1aea3704a4f94931b12206c74585f11dd23bc495e8eec9d6b3ad47ecc46b1d8311947604eb59d5239b623e8ea09c6f01fc71b4d5b9ab64e147154e4b89524b2a71bcd9f006e02dc71b8dfa81db367c01b807f016e37ec03e807701da0a3c71bc129244226026dece4b1ca24e9c71d40ed80fe00dc03e83bb00ee0f1416d807b00aa367c0948dbd01da35d423e8d6c81db02dc71b847d1b7234e4721802b01420b340764e379a7e37047258d3100560284076c0ed0e6657b26dec07700f601f402a80b71b7a34fc6e08d751c9634c4af34dbd80fa01dc6de95cb134538ce6b68db91a72390c68b802b01420b34af24dbd803637ec3218601003a18a42ef807700f601f402a80b71b7a357c6a98d190c2200ac043873308aa041c40593250c7236046edc5e30d1e35fa6dec07d016e345c399810727a6375268bd3b11a411d1e9108dfa8e83390c1668d6c816f37ec1268d17016e4a943a385db006e01f41268d17016e1d1c2ed80371bb64a9403a8079078a15641dd855f04e63aa46e08d751c661d046de82e11dd2145c77882d12bd138ce75484a51d811d1e13982651c4502de05b8ce68e83190c68b824d0782157c9528ddb04e609947548d751c46017408986010bb600dc69f801d001e00ac05092db043e087419882a30d2e4ef416480ef0e8e1d04af54ddb84e639b268bcd17049a17d47df4d179bb602dc1268d170bb6339c01b807900f601cc33d94451c6e38cc12c8e3e9c6f09646af4e33806e01cc1dd8079078a0b6c6cf84a92b9604944d24ddb8d0202dc6738ddb0c4a515a6edcd17049a176c01b800f283e17d410f801d016e339c1dd83c11bb60da4719868128ad38ce1e283bb00ea091433d82e09bb707dc2fa83c10abe0cc434b952c8bb701242ed4d17816e345c13286811c6d36f61e283bb277a541c9af4dad894a328a67fccff1d81344e0c181ac8bb7180415d821c816f36b46ea806f016e093401b8d130bb536b605b82571bb534163109360816f09340d38dbd016e4d7c68292a0816f066c0d3824d0ab2157c6d680b70bea4ebc4e040b79b7a36b421880b72b7936b66de8dad1b9748946e2c123006d36b612693470bea066c2ac855f034e143c1e283bb078236b26dec19b034e0934035806f00e24d1c2ac855f0a1e0f141dd83c10bea36b633d8fbf05ca0dbc6d68dd51b7a35a475a8eaf1d4a0b4c1a784f717c936f66fe81bb157235c46c084f5069e31ba55cc2d309523f6455c4dad8ab20f141dd82e50abe143c6de8d531b5a36d46e28dcb09e60b4c7194d138576344a67fccff1d5157e6007803f006d57a627c8c02a7f74fec39a47778be20c7c3bb55e780564ec405095e581da1ccaaedc2852891576612c82cd0692525c96b8226aba700fc04e55c9837a06fc0fc807d004d4b4e9698204ab8f094c04340b7837a06fc05b55c1865e13a28fdc2d30c2e129c8fd40ed83e21d14083822b044e03b42e181670e3556ee299844eab6f12946f355af82160412a47c5e104c218e2a41c075021151c676393331c8551b62b983e10dfd515e12c8e5ca88b09647285415a392105a9fbc12f02094f9e5ac8b2701d62a429f1d38f27bb129c2528eaea73b15cc37f538f8ac615642a8855f1ada49bc2518d68a703129459453479bee096c6ea52a584b209cc72552218cfa382a4c0c1bb12ba158c1e28559077615442af82e1130225dc0758d6d24de572c251807d1ad1438e67995d905f93f7e1668b0e9f731194a2b4ed9859e4e3c9994e77a4420502719c4a9180536ae27a94a09b3f00dc690810f0232355c0358ce69a9700f42f9949f245e10da511ccf30bce5052199c46308de39fa01bc037066607e45114d259cfe128c7484d1380865702682c6251a09001625180049a0b17d431f45db9b9e098c6ed43338bb61dcc2ed8333290e379a3ddc5630ab215442af8d3505564f9a2edc3331a2637b401b95bb0bb63414ae5867b1a4a00d41558d3119e61dd43bc87430f76352c87195c69a9757ac6b480450fa134c66ba82cd1c95349670782cd1ab534162ed83bb078a0b6c19983b31a260af468285d7112e0aac9318e1a9a0b00dc511d2a5037a06fc2178045004d176e19980371a6a176c3e8d36f24c5176e2b18551008a1262199cd131bda00dc1e281bd077606fc19987d105b6176c6948d191a4a093c08b84a5059a2ca445e89a5012e009a2edc3c50fa2158c19983b31a260af46f680372b76154424c83bb078a0b6c51181bd037e01149b780270bb622ec33c95ca99ef12946ad4a23837a06fc22c8cf7008a009c511867b2b96225c45e82ab1fbd33de70b8d671c760aac25282cd16f91f4619983b3078a344c15e8ded006e56ec2b185511a421dcc3e88cf7093133fe22c8e8a99ef) (q (ReplayFast.packedGroup 6 0x1dce01795df28b11d162b180ed016e00dc6cf874500aa007475095c900f601dc7194745806e00746cf80ed1bf6000c03f83c507761d14ae4807705b604a44d1867b2b951d1601b80551b3e158c00180b71bf634d433d802b010e1ccc39b81070fa601547579333096e38fc03a93e28ac703b400181bd0372158c015802d0e8a342c66d8d1b2712518469e8d2d104a058c19b8772904b000c3a28563005600b468d8d0b271234f466d94611a5a138c3b9c6e31a8d1d166fd87450ac734a42b1805d088a03b400180b71bf61dcc4128d250f66021c39992a91ab6353c9c793e3270a3b1a6a7c05d016e021c39a923d1bf64b2c30a849528b23a42692cdfb104a07e405b81bd037e06ec03a92eb004e042c2178d4f00ba02dc0438735247a3a0ca2c9050904b09ec2ed477380ba0f141dd81bb05ba2094082810b010e1ccc0838772904b209422287b325964e3c9f18d251c851ece08f87b29a7f007497148258c2a1874728456380ba02dc6cf80870e66041c01b800300fe37ec33d8825088a367c01b81bb025234fc2b1938f13ad34fe22291d12b965252412c0750ee737f49998dd48c1b10dc917820481db003c01b8049008e012c0148003016e0f141dd80ed0ee6189469488251aa60b84123827f1ada017469f860d1aa202246ba87332552356a6a8ce911ace044ca23460d801e00dc02380291b4618346a886151c9534fe7398d630c2a34fa6bac7470e761de26b6ce7f1b2e386c6b48e630be6044ca2d4d5381da34a4412800f005202dc912810b1bce37b46a7cdfd19f7128c67d4d29800619ec6fd47739a5203b46fd8003016e19ec0078037009638ec71f845f005239443b986151abe34fe0898e4a9a5303b46fd8003016e209433d82230052003c3b98d251ad235b49428d7a9a4b016c1118113010e1ccc08392a9266651c49e88eae904b003c01b804b0f7b1ef422f84711d411ef673f84651d051d1e2f9943a81db003c93480039bf603b40018df708fa11dc3a3435f83ee01240134003800637da11dc4a52595000e0768dfb0476000c0188746800703b411d80030e8e37ea001c23b000602dc1af882500aa01dc3de8e42904b0d7c11d8e4300b602dc30895c50f7b35b408995c310491546089808686bf08ec001843101da01f4ae480470aa2042c089835f244a35421afd393021618c403e80b71d8e0d7c305880b27b611542668089244a3a723d9c1131ad918360898d508aa302dc001881900fa08ec8f4835fa74e3b1a11dc00301da02dc2a8823b001e012c02380491a4a047c69495dd1a7e179440c93a7278a38ac6d1860d28b63bfc73987bd274e413c3d98efb06be3b7a69fce170bce3a4430588190c7134a6025811f0092011c21880b71bf634fc70b8d931ace179c02b80870e6a1154936880b040e18e418f860d0c163a5474c8d291d2134fe08f80b7253e1ef63de873d011534a6321868f0bfa4b6a692c11f016e022c076823b0092011c02580150aa2000c05b845510163494694845510161cd491e8431016e37ec71d8dbd1b1a190c314904f278a395430685fd1cb21a3c2ef4d29816e115440594889a4b385c7078d198bca345e308863884771544001843101da02dc6fd81bd037e572424a811f1a2e346404387350e6648f4083929f1c2e38ec0fb8825004e01dc11d4d19837a06fc02a805b004e07dc7074d1781da154408f80030862572405b8d171bf6125405b873508aa48f4405929f291238ea68bc08719ef016c6ea4551800610c4076807f1bf600a4018802f005a572424a8e171b2618042ed82bb04420cbc149400381da37ec00185510e8b00c424a8de08aa302dc6fd81b9037e1d1467b8d190216036468b82a305761ef42a890509a3333dc05b8dfb1d4201740438735247a345ea33874699ef02dc08f8cf70e6a49aa67bd23d19ee4a7c6f04cf7892a37ea3a2cdfb016e003c025804901921d1491e94671cfe1d1c70b811f24f51d163a2873501111d160df81bb00ba016c02b8e3f1ad20b6407f45518e4e1fea001c0ed0006047c7638dfb0e8e02dc01893a701df17949fe400381da02dc07780030aa23abc3a293a71033202c22a808a8e8b1d146fd4551816e37ec02e860f2596021c39a8455247a202c40c94670aa1206605b8dfb09464e9c3a3c4951d05000e0fc80b71bf606f40df80010052000c018802d0aa21d146a7823b00ea009c2178e1f1b260aecad48e950bc64efc7414745892a39fa2a8c4951d2108ee24a8d6681df03bc0768dfd0c22016c05b8dfb059e4ccc41c87810b7e179440c8673092a349474140ef81da01fc05b8dfb1c7e394402e927b1c1e18042ed82bb00920a4c11083311caa390c2f193be81db03bc0768037078a0eec03a82dd047503b66fd803701de03b433e8eb90aa203dc7ec8d9f13bd1546077823b80fe06ec9fb40ef81da00dc02a8d9f016e08ec7548d691a6a028473693b10e661d142a880ef05a21d1c75745518e8e15422b1d1df12fe08cc4d145519ad24f74750423b847603b401b80551b3e02dc67b846b0c1e15442b1802b010e4b2c39a873308aa48f4954880b1a324e3c02a80791aa6206c6c0860f1bf6180400e80b70ce2190c68b92db1bb6510a68cc03700f212942548db91a2f183c02a844b09e2006c40d946704463c0c6fd8e831d8e3b4c32188231d9a1b849c38e668ac7) (ReplayFast.packedGroup 6 0x1bfa75cc69906813ad617c82f716393a6616e8e9905c13abe904936b07953aa61ff83fb15ad3a96024941e9d4301249804e9da3961dca74cc07526c93a5618583ca8d9b17342e486cc9d2320443ba4e8b83d207ac743c07302053a0e17c82f1165939fe03782429ce7037c2ca81dc9cdb057c0ea4d3d8b0234f2733c29d0c8d398e1fd91f89cbf164c0ee4e5d87fe077272cc3f101ae0b0a728c20b0f7a0ce2725c16b1c8f164c0ed4e438ab6125a71fc3eb02be035c0ea4e3b8ae6560271bc2f905e20bdc5b98c1717a6082c14c91be9c67084c2ef4e2b860e4fca10bc3eb042e388e14c82be9c3f19d433b85de9c371614ac44e1784ca524a6fecd2529f937de01c94789be3096494e4ded80c247ea6f3c05b2bb13786308948e9bb71634ac54dd580b657ca6e5c4692bed37162b4953a9b83118c9df42ff84b60bfa6dec60f288536e6237922699ff11bc966484180b62102199c33319fd0b8e04982e29b6b03dc98e4db1805a57b26d1c5832b29367e1f694f49b370faca794d97807251ea6c9c26728d53636136927a9b1300d4a2c4d8580c240823a0c3e10e81360601e94589af701a4a4a4d718c0a56d26b6c03b209d35a61f894ae856f012415b4d6784b64f4a6b1c4312619206e033881a9abf102c9584d5ba2861b4c36d86d92281355e1f381d08577180415d4d5380a2502a385c5870e153546143949c9a9f01449814d478816566269ed1b903a602940a54d3987c215cc3af91cb038a53ac8ec4d3587de0564356833c9a6308c497d4d2d8ae256023b1c3f10ec534a668d85df0de60c2c8f34d258196553268dc2350cee4872685c58f0a4605ac27f91b50a76560a67bc0cd2ae9339e2c5856d0b4d336e94481da98670eb415f498187da0742486c0a1006639da485c713248920a620694aa8fa305ec20783648f7b0efc1d787bb84160afa3d9c2dd05c20294619477387aa53323a0c573038d12462c281d2891b19bc38642bb80920aec1104357891a12442b2435586ae0e941aa44a180b612821afc1bd037e0d7a306c5050d9512de414822a816f179423988388007000c05b8ce681db0e6c14540b7896e02dc0358dc4816f0eec1e28dfb01da12dc30687b300de0b6c0488071016e1d047528d711c8e0b349c08ebc8e8337ec07684b70c1a1ecc037809100da01c408585590abe03b428783bb078a0b6c05b8dfb0ee612543dd8ea10e8236e427a8b2a8f77015405b8dfb08c211e46b48d351c7e3aa4050867b23f63aba3d9d5f9006e4dbc24a92630ee737846f8845b1bcd183625b95f9037a06fc0478d571bda1dcc01384312b6e18323b9cd57077607e4ad688bb059a375225bc0b701da12dc01b8d9f077601bc1e2806b05b61ecc3b980711a621eec049897e8f771d0423184791d491ece04989768ee712dc01b80710ab2157c076806d0a1e0eec03783c500d60b6c6cf80b71bf619ecae58773050e25da3b9c03700e201ac1dd806f078a0b6c6cf95cb0ee6268c4d489a5088e1eea25bcdfb2bf212da3a2c5f3007a1eca076c74501da01c4afc87d0878302740d3828c81db000c67380ed1bf657e41e08037092a0ccc6f38ded0c1a12946e58d568c1b06f40df890b121a009a199c3331d42117474143c1abf203b405b8dfb078a0ecc1dd83c1037601bc03582db0c1a38fc7508d6927a60b3408b878113021e3419982fd0bfe4c9c95a849505461eec26f821d04420a0c19e460d80d6355c05b80ed077601bc1e2806b05b601b402a95f91bf606e40df81bb19b64f9c4c080911b3e045c24a80d90f7a3a0c15190510bca183266dc429016e37ec22e84631d06390c6dc85ff256a12540f893d309be34e43bf90f11b3526069f38091104b477c4d140ed81da37da3dec1b9037e0aec06c460d807a18323d9d04f063e506a3b9cd9f078a0ecc4c58977050e0af23a2c00319cd158e01e85f3040912de0dc81bf0cce0362076cdfb0d02382a001c0b71bf60f140de83b307760f040df807f000603b425b85632bc61ecc0fc867b0e8a1a043de842f092a4e240138d9f00ea0b8409489810ee609ec13f82d1067210746b1938f1f351ece6fd80030cf612dc2b195e3104a1d1416787b2904b38fc2328e428f6737ec25b85630e8a0f141dd82dd000601fc05b87bd092a4e2401b8d9f00aa1dcc0948073104a1e1422a87b3005600b468d4825a66651c42328e3e8f67492423295ed1b691dce0dd8105134a4f8c9c784a91d411d1675784651d8d158e076800300fe37ec1e283bb086257242b180371b3e01dc16d867b0252572c4d745638006514c6fd80030cf6000ca2e843101da5724ae583bb078a0b6c25b8dfb092a0f049ac8e8724ce4c341b78ded08e2359c6d88e99094e0d3c5f044b78ac6379c3a280ed016e37ec21895c9092a1ecc25b9225021633dc6f084312b9206fc0de802703ee209401880870e66041c99994870ee512de21880ed2b9212dc02d80571abd12de21880ed2b9206fc0de87b3004e07dc3a280031bf6125405b867b096d1ece3a280031bf6125421880ed2b9202dc02a807b00ee1ecc33d95cb096e176c1428cdb0062021c39a8733247a041c21b85bd0d0208ac72e4cdb9b6238ec7488e5f0c2e210225bc7b30ee612dc74194710062570a3b9ce2b0ee63a4225bc82526661e043c287d308aa12dc04384a70062359a412ce0f1c76))) (q (ReplayFast.packedGroup 6 0x1fbab2bc0d3039d4e6e0f8939b045159561ea86feaca749f434795e28d2718b4349553f873654fab28c40318e539663338e588e030f6c38053378ba64cdab27c793064516762ce8564aa0f008400d9506ac9b0fcc1e5564b84620e4c3e8520f87b2483a165c2cb0f49592609f900aa7e718f49f955dd87b25774af440ff8042006c07f46e98d7e147c3745647803e00640815645887e014ab21d24d25fa13a2666c69f1999590632482c0ac7f1a443595619ac7e5864615563f87020ddc62d563d861e0d9ab1dc305064158e6118840d24391a5e2638696ac6f3e8c08e9074ac6b046479956338d3a3d02a93c6f306220f2a0b8c4072a4d05b605582c2800f05c4003816c891b0fcc2465215abd24854a6c563183ee07e414655dd827e5772b17c20d01aa0b02905c40b241558b61868368ac57102cb14c3e50841589e3318706ac4b0fec6395623876256dab03c28d2c0e0a4ab10c13f0d3e0c8ab0fc6230bbd58761d78368ac3712ec26a561986f6307a0c7c40f031d585e34795a10d915856205890aac235844414561385ba0e4cb08c3bf1a61483e90787ad2c1f0e0420b51e587c24792b06c30d1a61582e1c78422ac13036c4145607808655dab02c17b26f13cd6ace817b1e6a1f42b00c23d05b557fe02495f98bf6087aafbc765107e1fb2af9c7670fd947963af91cb23ca0c748ec55ed83fe0b02af4c3d90ae204fc0e254fb8ae604fca7d55e787f6105a909c3e10ae61d7c8e592129c97100c72555e58d3a3f62af1c5c90d65484e3a092130dfd503e3af81c48f3b0144a07435382d6164c1a9879d03b5577e2fb86b2883b102420e55dda4560c8a7a0c57307c23d043a055d985860afcae5c0492861572602480470671571663995c38d7e3352adec40912154a961cc92a49d9b0fbc766870eab6f0b8416e807525d54a8610892a0ab6b0fbc356857f0e1d56b621f8161249956a62be849f0ab613b2acac3ed105d506e17b8bd0a72753f40218338905f0544a3e954c8f774e4ca0d83950f7620baa0dc7bb2836562e5e982f71939506ea0d958987c64b927a7c25f1e9d561e14f80c127d154ee2fd85f7067d54b66a9849a905f2dcc17a8bd28f431e84417552985ea2d4aa8ec07905bd543e0fd81f905b9541e08095aca9fb0ce4719821ca9ef01ac97554f5846a0b7a968c6f525a1062e0c58185004d53cea57807905b54a9618392a4a9d7100c7394e958de63a52a68c04700920cfaa57c2e105b652ae3159364a4e315f4938549f801e040a810c58507da4082966c75f2b01056e1f6815b259951f6719947d06713bfe41a94cc9c670ce4302833c82bf057c77f833f061638ca766c33b0c023b32a4ec3df299951c6a388c16a92b160ca4a547185e251c2a4ac6630e1d524e2c1870ea5970554965548f80964c02a44c59b03d951ee97b800f260151e68f191d8a8e30bac5d4546b8afa125a0c7c59b031e07b2a33c62d0d91506ea0d82eb182d5176389870c89ff1afc25d851f02d613faa2dc62f0d913f667ec8e3aa8371eec5e953bf881647027a0c76528353cd69df836884d73d0479a826b1e9151662a484e6a0cb419478f905f04c241e28fbd1f7082d515e35f94478976336e2c98cdaa7a301ac03782da9d0705fca994e379d062d4c1778bf08f7738dc9e887bb08123272a22c555017e02ba7a1c2571e854ff61f091e48f774f441dc83eb0f764ff29e8ce37193a0e5c9e8544388ba3daa9e8d20d27a150ee1838364a7a34f449c94eb987c23ae2922c3e10ae64912a0dc83f0e014f8e0f4807303d54f4660b93d1072a4f8a37cc7670df1502e67a82711a0d4ff69f18c16a7ef1ac419d53f38c76177a94bd29725ee0b0a9f3c6e30df94f8e1778b72a7bb0efc15e53d19c6e4f429e9c71921754f461f5841b19394efe3178075048d4ef631086c8a7631d94a945049a76209a412e9048a7633c741288f1aa0cb419412f825d1e51419683282751e394ebe8848f4f04d2436a913c3e1244d4e4e71b8c9ca71f00fc15e538780de4df29c2c2e105b618ac9c0c06f26c94dbe20491c2a5eb01bc97a525780de495a10bc661042d38fe2c08e3e9cdb16047364eb9a3ca476409c8eb8a6d715f4a87535f87aa1bf29acc719210119463678e0c8c9f0a641f786650e1e0cc415f45bf8ca216fc3275347881a0b8298ec159067d4c36058930384160b0297cc38d1a254b8e33382c0a59b084419c52cb84220cfa95ec3ef0e194a9611887d08f77199c3dd52a182aa0ce2386c6630e194a7e035807303554a760cf81e8a5130ffc739527ba8d249be2a5855b093d38de71b926b85ee2f4a933c1fd1d8149268e594f6a48b1bfc90a8740a45f1524a8e4e378cce38da913d1cb0ebe0fac2b98d390e821bfc1df94d0a44b159c8f052218dea0a741e542c782f20b1a8fdc06b0139479e06b81cca3bf05cca8251d18962111c2555143880a07728a0c1bd0612479a878c57307c23f640e2504f8a3206c2776c0fd1dd940860ad95869fb348548ec4e8b83d602947454f9b8d620cf20a4c14902b6009a5a3c38506f62d1a781c33f1aa613aa77fc3ed25f13bee1fe83ff157d3bd605887409de30efc1d883c51d5d3bb607d80269dd317442e783bf07620a7c19e833b009a3b7e0a280269da70c2c34b4ecd86760cf4763c04d04393b0618480269d7b0f7c2b98e3b242a) (q (ReplayFast.packedGroup 6 0x13b221dd4a9065610243408420805309346a98f211d4a507c0148d711e5e17bca308f1509a210ec3dc88112e763cb478393911e561a04799573b849a354c12d8f291d4a19ec24d44b78c2212dab9cc6670d095cde2c7856b2d0d5cd606f84b32d11579e1bd95e6ac7f166420581e8804b0c242618023004a13b409b8605251a58faae5c3312b954c8601882750c1e4c849e253af855a2c423bed3af04ba094479f42fb8efa0beab99c0cd09355cc61a28107269d4e9601582592749571e01795c6ae5f016c12c8086a5bf187496f572da0a244e4809c31f20255cae825905f04a63c7ab94c3ad075e115cb93d3b506c9574eb7895d2ae4b15f4272513da0a2467c18d913cae474ee42d257218ae6168c91b91d8ae3f0fa438a8420a9c70c1c1c694e2ae3b20ac9af571b87ca4faab8cc56d12b551761f4945cae2f188c2275715ab46253a32cc6590c8d5c4e1e7960ead57162c29185a6aa6b53643509534ac0b0e44b0244ff8b2613fa6e5c02f1b9533fe12d8cfeacd70f4cb55560d880659aa965c3932c19477e1cc92ca8d2f051c8ef431186221a5a1e2c3c5000619241d982c2ae2300bc82847b3aa1e1eca5a2c16516891d4e21387528c3701a430d4d0b8d7e342aac9c40d2b25554e03d9552adff0f4cb7f5527837a549ab87c3fd07f62f9ab67c43103f25b3ab86cf5f08de3e12b85c33b20660ce2b84c3df0df95c1e1ee81c6ae0b1d7cb6957038b1e2a72b80c3ad06d15aae1ee96aaadff47dc0e35423828a508a7a1cf43220209647a84f4384de3d0ab7ec58f0b162c1aa35c4df28d55bee26e833cadf30374b4156f78b1e25cab7ac75f0e8202c41f582c3077e34e2955cd390e820efc8e249a987fe4aaa4b0c9a912c1450e06e9142ade75a8c31f56f1802e003c06c5583ab0616a2b59c6310bbd59be2c7875d0ebe471c3f981dd022e16a2785d6b31e16047c7e44f11acde5bc408f8f10ade359bc7f65697ad0a3d7cb4b8f84addf172492556ed87ba0712b75c2eb17595ba617896e785ee2e12b72cb1f05ee261ab71c3b7075a0ceab70c15103655b7e58a9591141d5ab60fb96acadbb161c38756db8ad615b45344e99877e0c1c74c56ab87c22eaa736c3ed1cd9364e23e8d928613130c184430b86165aaab6cc47722b55b5e33295b4a817502c13782731cdd5b562968b5eada70f4c0e35685ad0a45a422f917aad5b07ec15f569788ba3db2b42c46b08ee45424aed68512ba0be4b56495dad2e2572b68d4690935508e2629422946714b451956cf8c621952508c52d14215b363128682ad97060ca1d4f9b898e3e6ab64c5f70bf60cea648c56b0ad23242b63d59117595b164cd89af05d22752923c4070812491ab61c5230a522bf2b60c5230a52332ab5fc3ef2b4a1c3ab5ec583092d05261f69267067a0cec0fb8148ad774374adf56a383ee5a8ab5cc21100a5212eb5b884b05d22122b5bc2f705e2225a63dc52d18f532be2968caea20f032401343098612441ab5ac2592509526e300949aa8470c24a1149a9933e392c4d456b38226045c79256b18d5e0ceab57d0a7215a1b8483a56ad92be0bccb4256ab8d4e4bb2b54cd5309ce0cdc2724dd58f6e3752b53c7d709a559ce2b5856d0ad229dab36d6732cd95a961db81369dbf011c76f56a383f20a2ab50d16f231611ac7bb568d86e2105a569cad3070a0dec546567facfe5a3286ec3d307a20f545154fa9a1ba5a847d4810d1e495a8608881151e0d5a7e03880430139560e0ae81daa1bb3f247cc811b1e1543562c7958303b5434602191fa9e732e544df959114993cde2c585a684d73ce48688f3704aa09b413550d19e7209d412f826a9e6f3cdc13090d09e733ce486a825104d209aa86ad10504a63d5a79cd0dd21aa097479c569dad3a3ea408c8f24ad3b047408f8f06991b148c2948c8cad370c240a28136ad3301cc03a943aad2f0bdc5434b2585d62fba4bbc97716495a561f681b91d83482476083caad0301c4096506985a20b34834567b8a5214b44ec566f8226045c7bb4b25964a59bcb408b14964b2de459282f5134125deb3d8976ad27174c2e486b0a7ef07dc0fe93f6ad2314a4580568f8c6e1baa3c7c20b0f1d12460668490a7ef17742e893f6ad1b2a3c55a82e715455a2e3b983d523f15a262c783ff2d0f16a40ae81dcad0b2a3c55182f512cd5a0e20295d495a72a3c1be8ad295430dec5504c798a5a14a463c568185ce0bac4be567facfe2a241748a86acff0bb41798a9eab0b163c1ff9584acfb0cf43478f9b9c663e6ab38c7db0b5525deb38898b05e625dab3dc2f705e20be4587567987a20f544cc56778b1613eab3acb7907be2fcab39cb5507be2c52b38c2e905da25d2b37c2ef05ce2642b36cb4f299a2d526b4c5811ad1006600c800f02c559ae2c9816b03bd59a604d812caccf0ffc58556659aa6551435d849aac830e44211539d87c21d7c8e58741273a02c4b20549f8d3e5772666c6bb295a0732627c6050d6531166228ccd189d311634e8c449aeb00c46ba414f8c020882068c0d1029e0732008c011293d598e0cd81e8acc300440078100acbf087c00c85cd062559761cc821101320a2a1a9c40306a552fe1ec8571297d596e60d9606acaf16140a79656ac1b05d4b0651e787e2479a996c59b2659311634d8c448e1352c4aa28708acb30f3c19147ef82ca) (ReplayFast.packedGroup 6 0x33c41e383bd0786188430f83671a2a0b746d78d0ca09b10ccb0f8cfd19e21bd437985df2ea23454826844b0a121b1a826c61d00d2093437986c7209a1b22ba8ccf1077a0f0c35e834b06ce239c67e84591a01587e37a86f30862587aba5c6e50dc23b8a68ec02b005a3472ba4c6070de61bc49cd57438dc23442b9dc6db1a2950de26e9468a86b188c1494e7d8de21b4cba58e7909ba5a4a463c8c71cc24e449f7863b1cdd046e015811b010d231e0468293011a33d4a1a8e6508be38e41e383bd03ee17ec463861f05ba39d41678bfe918f38e437a83c70de60ef42ef8e7d05ba39d416788c69cfb19fc73e54358dea1bcc0fb843127de39bc2fd961ea7df023431a8292a77b1b5c36e8eef1db64e6e26e86b09a330234149863b1a3136be1a58da7859e2f9a68cc1f707860ef41b2808d052617ec11486f50de64e442ef843107860ef41b289171a32369c68a8eb708be3a6a6d3c8f106960d3c6d74d1999e2390422f8e3c8897112c6818ea708be3a22225c44b19f211a4740444b88b611d467e42298de64ef2046c24d04f20a0c046822908963464a598da69beb37d4744846f1d7d369e6d383c3077a0d942ab855d1e5b143c3654dc99cd6119c7324da785ae4e6ca3493271b4e3cb47324da785ae4e6c26f93272e860f0c1de836508c61b2c2788e690dc2395c6d393171b914e6eba183c3077a0d949cd845d1b6638f473086f30de21b8436486cb1d2e172427886b1262e13846ca539bae860f0c1de83650de61bc47328e411b6e1b2c27893171b321b843648eb30b924ce627086b0a64b4c9473d86e11e094c9636d973a9e5b1b847594df588e611e47424dcd9bea11e46f74dc78db639a26e1ce9b1b1f1b6c7304d1984520a0c6ef86db1c11112e22584511a313616b9e882c9a330a0c2258457045220b4225828308ae5cf4114444b811a08a40ce844b1bd52f7e5ef846308de3a025efcea308ba3a12416d3ef1cd5142e285845d08ce3a22285cea708e63a02225c4671be908a61438df8811b0a1c2258229011a3aaa114c44b050e0934ba4810704f2393495480691af64d3c96f933305920d14ba884f126723baa046c44b050e0934ba48107050639bc13c8e4d105a370c37982291aee0b340308d85044e023430483450a163bca114c28704f20a0c2258431049a5d240838e6f1c9a1bd42b083c90aae153c0fb94871dd6185c167822917be0d2c3498ef297bf1804341482d8dea0194a1b8349266618241138f2d1dd5112eba492a9020e0a0c13c824d0dea0ef41e1844b06ca363c3088d6717be20b437985570aba36bc6aa806b1a3237346df8db70a1e01a436893330c4e371a6dfc62d068534666df85570aba1af41a593750a2208a46db82cf2706371a5efcd670c222f7c6d78d551a3237341a5934f045236dc16794871b8d346616b8db700d235ec96f9333059213c499c8dc697bf184437a882d80ca50dc992822b266639d473d82c92735112e126827905063464402923d089618243088bdf2e85112e1269749020e1bcc4168d8f045a0d14ba8844b0c5a142e28586d088974aa41268107266608b41a2822b05921b2c37a84f1089650d2ba8c2831bbe0934ba48107011a38226c7c2791bb12f7e13c84310dea1bcc0fb93910bbe38f43028e571ada06546c7482d905a115c5ef5435a7363ac25efc279286920b613c8283105a2f7cb9f80692e9b1b6c75b54359bd601a46ec4bdf9cca01a471c482d84f20a0c5ef9435105a50d4ba6974b1cf55d36a1a834b0dca3b925efc3c3077a09e414183672e92041c37a83c72e9a0b6c5ef97511ace0b3cba78d7caea31bd46b082d12e9e394aba6c3c3077a09e41418367078e5d345ef948705b95d3613c86f505925d3472d82cf1e025d3e3148678ae9b0a0ca1a974b8db61b647355749850e09e41268283100634646fc57478de61b1aba0c5c90d8d4e6e3138678a7231bd437981f7085e181c2ef4f2d859219e274fc2cf0c824e6a68cc6f50ac20f242ab854f03ee3a7c2188d190c0e1a4c9c84d199e5a38e468c8e609e5b10c437a85610de60f242ab854f03ee3cb434985df0c525d04ba2c6db1d355d069d386db1e013cb630086051e5a18443708e569e5b20cc3708ef89d3f3cb4ba097431d3e4f1473057438c1e18447204e9f90664f14747867d1d3d5d0637a86f303ee10bc30385df0c4e4e42b9fc6db1cb54e469c8973d8dca1b6473d5391a72239ac73d93272e771b4c73c53918dc24e449f7c6db1dc94e4699386db1e093cb67968e651d624e9c37086e51d023acc9938ea69e5b3cb473a86e11dfa4e4474993270dca3b829c8c5e51b7a3b22796c60f274e18e42f18f2d1c7a4a147424f2d9e5a4a1473486e51d7e4c9c7684f2d9c72395c37293271c9135c67248d671ae5207e2f285e31d2d2076037827d013912de12d8069096d205e15682048c9b018412d82cd096d10ee037804304f202720e6c3e7039900a62fd802926d23c72014c67f1e5a0b3c2fd86811e563c9401494491e4500a6320861700d2128c3398817103e207440787870f8a35ec224825708b2118478f8f211e4e00a4a3482a309ba19342f48f2e805335c47978d531e42518478a84d11d4a52a4783941f001e5a74097973b055e3cac9c882f327de0e2421d824300523c729c8d39113055cee9c88994a7df273c9c8c57d27de))))) (q (q (q (ReplayFast.packedGroup 6 0x338e40d87b501165a7c1e383b5189f536c6a948c7a64e171a40dc07d0e7a206c74688338e7a07dc30380ef1c9a022c6a98259118d206e03e847d08fe206c9c888330db61b4c73e8da51da120ce2ab843103ee153c37a85610792181c3498ed690371bcc744881b1bc23a6a40dc6db0da639846d28e968f8f10c437a85610792155c2a781f71d26181ca34869309ba1efe78086d31df91ed60fb807d19f2181c2ab84310a9e1bd42b083c90d26345439e8d071a0251a423c8d0309ba1e1e3698d1080fb1dec23b81f700fa03bc239846f0f0e33c437986f50862177c31485570a9e15841e486931a2a340c04583bd07861144672836f069e1b466868cf1078e0ef416e825b0da11e1e0fb86f30dea10c42ef860901de3afc0ce81a3034e40447228dbb1b3a39a4278825b262d171e0d181f1834e0cf203ec77b08e611dc30286010b92179421383432856015403d807d00e233946788d031a12344467086111a32343432082d303e2239c68a41f183e21a341a785c70f0e08ba3bdcdf90e7b07dc2fd961e8da30b3c59146198de618b43bd4435ae9639e436f8e6a811b18bc732974d1d55022e045925b011a37aa077c6f50de610c4b59408d81de023430c8cf9086a022c13d8d070c1e09dc67a824d0de61bc436886e11a22313c358833709924f6c67146d1811609ec04680ef1a0e09dc67a86052e851866045827b011a03bc683827719ea4e44317973a85770aeca344435811609ec04680ef1a0e111477142bb89be5bea077c08b04f603bc15d84651d850aee045827b01de1bd437982bb0c12186430a8ef31dd61b2411886788577022c13d827701de39bc02e824d057618143038eef1d1a1b5c01886d08577022c13d827701de39bc02e824d05763a3401884351dde1b5c368cef31cae13c43df44358062093437986f10d62132421a80888577022c13d82771cde1bcc37893910c5e4ef477940ef811603bc9c8862f05761b8437286db1dca5d2478242bb811603bc9c8862f04ee39f473d40ef88d6183c0458277049a0aec73093c5006203ba15dc2bb08d6017499042bb8f6a3a5c235860f00ba093415d86d12c050aee3e387c50e7a202c044948b106600b46998e8f1b2a0cdc15d46d189e2022c235881b1b665d14379862f06c61b4240dc4f10de6206c9d18e9a8f6b022c13b87b50dc239823dac08b04ee1ed423594809caf1bcc9d147b588d6183c37987b52552580c36986e109e24e8c73d48e78de63782306c557085e07dc303854f0dea15841e486931cb636943698e568117022c6ec45099c8a369472b85e308d636f408f8818845b1bcca33408b845a200c083808d0a12022c473824d1b4a344436986df1a2a340c306834506c24c64672460d8de618349088cfd28323432116c08d0a12022c4738611049a1bd42b083c90aae153c0fb822d19f210bc3038da51a22178c36986391a2a1a4c771d2c11a01207e68084791a0508b6046808b11ce18441168d110dbe340c37986d31a2a207c22e8cfd1bc318b428286c6903f09349e2422d9b4a1422045c5091b4a239c0458107100608b4235824d1bc2184440f86389bc31424473808b0f0a11540838803045a11ac6d287c525be13c402d93a51bc2239c1268ee311ce1424126838b2eb21b2c2f186d31b7a3b5a771cee31b7a178c6a482bb1df13b8e76282bb1a751286303842f0dea15841e485570a9e07dc68b85e31d663b8c34986d91e0908b6045810710061e1422a88e70c22142412681f71b4a12842178607045a345a6d7c6d3218908b602d85e10bc608b477c847d274a5d5a68bcd1708fa18e268bc6f50ac20f242ab854f1d463b4434992c2894314246d2808b020e200c473824d103e345c23e84771d09022e02d88e7049a022c23e846b072b359c9998ec91d46521c6b7422d8bc63b42045c5090de61bc49a48e030a12239c045805b2742202c22a8805247a207c250824d2666184411683450de21b4c6d7803126ba5cbc34f869b05e20e529d0c81f049a345a6d7c6f31d3648447494395993e0e546294da58de61bc49a4432f80ee040a045c05b11ce1844284824d266636bc764811f01160cc41978efd1b4a178c016904d8c724e84b97408b80b64ccc303842f0c2208b41a286f50ac20f242ab854f03ee413478086931d62022c9a1c73325524d0c96f504d80b64ccc37986f10da641326d7c8e727220934308805b045a142437986f10c4e4fbcba893a52eaa36bc6f086d32eb25d6c15d8c4f1a915d6e37986f1189e3be2bacc3311df25d5e24a8d489b5f239c12685090c22016c11693910c4e4fbcba8975510064aa46d757559dae5d4e08f808aaea3184437986f10e661154954880b25be18e435f85e326923c129f7d3910c4e18a437986f11d6e1b4c75993498662313a826cc4f1df936be35f92de9a331bd41e383bd0c52521c16d867891cf14241428df8918f0a8c9c8805b0c523bac761811f1db11426284808d0525142631d81f70bf6587c6d788c71a32023437a86f32722177c2848e8111ce11c475148e78de6239c36381830d91239e72083bd07860d9c75b834b11cd1426284845f122d23c69a492de8a1309343798e3d0c3a23c474d86c70d9213c4284834508964d3c99e960291e338f41de83c30d7a0d2c1b388f09b5f4fbc4638d19011a07dc68385fb1b5e4e448268cf89b5f) (ReplayFast.packedGroup 6 0xcc418093910c4a37e4224849927220c0431786f5085e1bcc30392db04e61efc284c05d05a63ee46e085e31a91112624c82d30116354c3338d088603007424c93910602142408f82d30116112430f86271dce393477985db04b2208430d4449823e017424c93910c1200743198e53094611243e187d31c2518ce08f82d309324e44045801d04b24a1477b8eeb0bb618843c38f010056186a284c3c7077a33c4683861f05ba34342518d9c86030074180850919e2343412d92848a1318d42228499272218cc169808b003a0174139850913b6047c043802b0f0e176c6b249db8e665cc49a14787a50a3512284c2d30116393c72985db1f7234aa180c4992722189c3c382730602396c28486db1c710c0624c82732722189c1698737003a047c180972e8e6f18d424c8607011600b441085db218a368436d8b431ce10c0624c93910c4e022c6a982a3003a1ccc39b810725521e349a792df06020dec35f97511cf5208624c8607011600ac68e8b431a5d1e1e24c93910c4e022c3ce8d150db633d4198878685a712649c8864913b60b4c6aa8de119fa022c24c8d530c920f1c1da82c3003a10bc303939113b60b4c6aa8d070bc235c40528609088a35846788d4d04b612dc31382c91a2a208467280cf1d0d358616984990c92181c21786f50de635826b8cd070dea1bcc670864d19e2358696d86829aab0b4c04584991aa619241e383b505864e4400e8d871cae18ac6be8d551ad63aac72085e10c99355672b808b0932354c32483c7076a0b0c6be93910c4e18ac1698609003a3a342528d611b0635dc6d280690bc218e441088031aaa041c954819d268a35c2746c01d194d395e32482d30d0535f604584990f3a014421783c30aba07dc6be4d87811612646a980cf2d3d35f60358123014a4bac93982c71dbe04da169c08b0932354c32483c7076a0b0c4ed93910c12007439e861f0c4a353406790d1194e0b4c25284a31af9353667e8d0d19e2190425182cf25ce4b824edc6491b0e276a697cd411a9a1b6c69749db89324e4472b808b09324e4400e89db0c3e18946538b5f1d1a128c12c8e409d1b096472949db811612646a983c7076a0b0c9c8801d0d06189c06789db04e62d7a4edc5570aba143476d8eab1de6047c27989da9d13016c08f82591db139f65a184e89b0f192424c93911b0e395e39e8de18c521a0a6c3c4990c924e4400e8d872d9a37fc6f596b51bb1361e24c94690ac21924a359391003a187c3158df91bb2361c2f0802d1b85372603992ea9b870984308811f209936ee1678db2989f496c72742d385a63ac255bce65077a0f0c31086251d6e313c72042e5a8162d7a169c0430ce2007404583c70aae0ef421d91fb013a39046b582e500da0b4c5fb89a303da037c55b4db384b2046402d944e9b4b35dc12d8d609b3b0b3c5fb4d9580c612949ea4d739dce306c8624d4981163be42ed8d489acb4a1477b4d3380ba00b40444d198de618bcafd4c4f86ce09749514b43809a517a2e3cef91dba1b54862425f859e2c9a03ec07d08ca117c742407d9a02116467c401d84be007403e808b078e0ed42ab83bd0932354c9c886250c3e171ca6d82dd1d1604146f583c7077a0b7455c8d011a1a33c467082cf0a152ae62328dee8933022c2b0854f0932176c24b48c7903633f4751847b1d4d206e40d8d0108c2340a40dc46508d23afa2e3c08b0ac2153c2e38d530931171e1e383b50cce0b0a12fc25f1bf1129e9608d0108d63a8a12fc07d003a4b0412f846b1a01097e03e801d25823a8a00ec07d0116010c00e95f90f3a097c5ef8eaa84bf022c00e879d008657e403e8bdf189d007603e825f17be206c1de83c70b8e01ac03782db00da007437983b50de20f0c6fc81a7034617ec20d833d0d6214d43678ebb1bb2356455c8da884bf171c03784330116181c9c884a7168651a4035806d04be231a5a1ce4508c239240d38d18918f0ef41e382db0aae07b41e18d551ade11842318d731bf2069c7df85310c3e0d94463425f894e022c2e38d5327222d0c21983bd078e01ac03782db0aae01b41e182cd0a1636ec6b284a91d92187c6fc825f1a6535964d28b2905f2095c5f583971cd1142e25281171349129e045807d0b8e354c9c88b43077a0f1c035806f05b63a8c6b58e410a160b347558117134a187c2538eb096870f1c1da94da95730ef42ab81ed0dea1bcc1e1855d03ee37e42fd85df0c42187c1b78517157237fa285c5c700da01f46db806f1c8201ac6b5808f0116155c1de83c304be39940d3850a84bf07b41b8825f06920d944bd8a8d01be2d0a68cc3b50786392471e81a31a3134ce1da83c30a16069c0d18e611a334c9c19e450b80fa153c2ae850b1b9251a421295c0918f34646b08d65118e360a68ccd191c72396c72984f9069a0b445f24d19957239d478088c784ae13e45a245c7808601f404588c7085e173c2ea821f076a0f0c40d8bdf0b8e4c7c671ceab189f3a3422c8ec2918f022c1da83c319c6313c463879c99c7022c021809d19c6007c03e83b5078607dc40d81a3034e3464a90947d043134662b0854f0931338e02183c30aba07dc01387b5189f022c021809d00fa0f1c1da8c4f1037206c6718ea708b23afa671c46d08b63a8a40dce811d0a118474447b5833a068c09b407d80fa206c3da877b19c637d40d382d71b85)) (q (ReplayFast.packedGroup 6 0x420c846908b08ca128c30a86411e420a04830873d80d20b3c9c593328e6f10c421787372106118c844473788b211bc84c46d5886210bc849845921451b4674893728d2711dca214633871a5b2a284c1f303ea0eaa267c13927f91336217908486b71a6409c90f086b30d6c1ac43c980b20f2224cc05d005e4b4a1e4c02f2be90d7625f945929dd0b4e1f394c684931ab4a71409f85a642cc8528463212d0096091819b034e009492d81a1278e00fc289809f0492136c15b8b5b1952099c80484cf099a42f48e99088856f0d7481284f721410926037801d0bb60d7c15b82490d050d7627a84f3205d07c60f890030996402a0f8c4cf099a423a04fc51303e2425c8299007217240a4a34842509f2421c94090b6804b048c1e4809f06ba496c01281f120a6183421284ea804b009404f835d278e066c92d81232536144c24c90990db2428224cc499205e43947ea449989e61b646d68fcc86bb027c1e481ad24b200945af835d0932486483c449984e2485a1aed0b304e241da04fc3c9024600fc0ce80bd0a1100961e48123007e009424c835d033a069c2988509276a027c84a90a7085207bc802902720ea00e494c813100ce4aba30dc5ed005112660128123093206741ae4609a2621b748c34499804a07bc1e484c9024600fc24c8609034e14c428493b5013e02ec84c842908b2186c033907920120c6401c81311ced186e0ff8ffd206e40e41318319264e125419f93af20851826012812306b91266091802508c611bc24c835d0a624c9c319449987921262284c06f03f2009c26187b512120edc1df830d05c2090a24cc47908c612640d693c724b645fc36991808933069c29893b508c641cc370909e804b0f2403781f9024600fc012861b0932118c237860d0a12182430284eb0a6218ce9da90828c3700941e490510c3606740cd92592269186e306806f03f200fc304860509d6069c29893b50c36117489386e122c5186e89786e122e90096853812309320094284860d819e354a284c03f033a01bc1af85db003a0f242758605282218ac3414025879201bc0fc803f0c12181c30284eb034e01bc01f81f90c1217241238607079200942844609843a087c18495208a1301bc0fc81230a120a64a9082e109865a92284c06f007e087435d85c91dd24d1c9c04025807e01bc1e4835f035a14c400e862b2702091ca08840d0b9a00942a5890901761422012c03f003a01bc1af862b2822172c2e69381048e10341e481ad0a6207e401295210a131aec36394548933136c298925b21d50f260fc806f017a49421aed25b03e20b4e16990a708ce4252169c47908c2426215dc5750b6507c684b8fcb214a111485981f108c64cd46ca41f1a166425c046c5e704ce36f2045c61d08ca047c4204029855a098c102401d803a023475f84992722022c3ce81f11cd20cc476886df0daa00a20f8c6dd0dca00a676b86211d85007604584990f3a0ed41e182bb011a12649c8808b0f3a0cc400e862f258a12649c8801d0c4a0234761401d811a12649c8808b1aa600741e383bd1c8a07c4761861f1d920b741678667164e1a140d38259005107c60f8808d0116126476b879d06621b4c76841f1811612643ce833109324e4431386210c5a023400e8ea31da239147618ec90bc638ba046c49901161e741da83c3011a0d74169932709be07c2169c08b09320f249c8862705a618d49fc8d5289433b743728e7088930f848fc946c87930b4c1e4973d05a620b41e4c35d011a1264303808b0a9e15742128e7c86bb51a424c430184b609c471c42d3811a1dec16984992722022c3ce8d53003a51a4180835d0cce3ab21aec159076a155c1e1855d067a4c9c1ae86210a1a199c6b98e710dba3b721aece6f1db60d74726862f0dba3bca1aec25726ea4a1477986271dd50c0624c9469011a022c303855d084a2d0c0d39398811b0b4c24c860701160c040468b4308920d7441984992722182400e808b1d5a3aac6cc85db0c3e18940168d371d6236ec720435d8892022c24c8607011a2d0c3ce833106020b4c9c886091aa60a8c217801d0dea1bcc0fb83c91d5a3acc6cc85db0bc600b469b811f04e6370c68b8e41100e202c96d878d08aa3ac417e95d11b620b246b58db706ba55521e4c1f70932181c077808d0c1a12649c8862901161e7422481f70c0e09cc08f8557085e153c37a856107921a4c046833106020b4c3048d53054610cc00e805b0e6e021c22a880b09423b643e3408d860212649c88607085e022c37a85610792155c1de854f078607dc0468cfd19ea1cf407786930c52341c67883671a2a0d2c368408d860212649c885090c4a18c40464509823e0c0404584991aa60a8c9c8850910663aac7328e410c3e09bc02d8ed91d61142608f830105a612649c88609003a022c31a940b0a12176c30d8d371cca39040158db30db60b3c75b86271d61186e31a811f09324e44304808b1aa60a8c303842f003a1bd42b083c90aae153c0fb86930c5234bc410861b1cea36ec71c461bae7e016c36d8ed91e01142604584991aa60a8c9c88ead1c9e18a402d8ed91ded0c06224849927220c0431786f5085e1bcc30392db0c4a186ca0586330a123c0436d8e748a1318cc08f8499003a022c2848cfb28e634743c3c4950d0518ce169808b1dce3bac2ed8fb91a81186e04584990f3a) (q (ReplayFast.packedGroup 6 0xbc102877510221e3417e82c926e65d3c77543958ac2153c24e40ef8ee2041c1ca8e4503f203bc301844c872b016c1ca402b9146007437984950cfa5b3c14788bb005641446808d3b1d92391408c82cf205100ae1e383bd05ba1cf412d802a8e7b00746788e111ca6364c695402b803a1844473873d19da38b4693847d059e00ac6d9473d8bce0aac39e8cdc91cf2c5c587847d059e343245dc01d1c4a3b0c6838d411dd63934748811f05565732451c01d078e0ed415e84951cdd225e03e8df90996383400e889720a23a1433e8ec90c1639dc7428df508ee069c680444d9da21b4c2264897899638346f1867d1bfe206c305846f1ced206e00e8dd28e7b11f40178dc28ac7598c97b44cb8a9e158424b444d9dae346472243618bd600f415695b880fb00a470686f50ac21bcc2a7807d03f218942ef868111e101f6706807d0cfe15842a7836126c61a0424b425f878e0ef416e801d076a0afc2b1844d04be132c75f84711a05132e23a846d1a01097e40d84cb055a1cf412f8e4e899715742a784e5003a384426582cf17f1206e2ae854f09ca2c5c5d8873d0995113600e83c7076a0afc7168ef91a1a3b84764844d08f62c5a1b0c8e7003a0f1c1da83bd05121a0416e82bf06c234347708ec9089a11ec451881a86c3007444b88bb1c42392468183611db9225e00e90511c8a225c76248bb803a22ec6788ced1a12225e16782ad112e206a45dc24d003a11ec08f88bb1c9e38a4167861700b65134ae348bb8ac2153c45d961f11e317e424b48bb803a228c45d82ad059e3842473c3c7077a239c16e83c3077a4dc41b78dd9122623c47044913a6e236a2478cdff069e369a40dc63d2c3d158e00e8e851c7a3a3c67c8e191d260d861568e8880fb38346f5807d0ac619fc34081a7003a0d8439e8e1104b233b239ec24f04ca33c21b0c36115722d7a2b1c0291bd61bd4379824d051219fc340863b0c7a177c1b08ab912250d866808cf11a1a1cf4684407d9c1a01f46f58229051200a437a86f30c7618f440d9060845315742ab850d003a0f1c1da83bd0cfe1a0416e82bf045239147248e5b1ca6118425184f3194508a61148361089a0b3c5938b29088e2caa226c01d1c5a0ab477b4361803a093c1738e2120a238d4279846117f508a600e8229049e38847168e3509e60b3c5c0422996322c5c2238b1a80fb155c2ae8229211e0d842878deb0052423c2788229068a188437a86f311e2438c872861d00d24d3c3bf878524da1f14226856305120e3c03e86cf0bf214bc2ef80150885158e34093610cfe42f487584590ac63b12875ce8509463a4a872ce4508ca11646788e3d05123412871c24d26c242f41278e4508b238f285ec01d20a2116470c48f1803a374c6ec824f11e1423e379908d8c421b1a830c9130bbd414e2688c46a09b043c8144e7d803a1bcc1da86f1078617dc73e95de86a31bc435a8e0319560d4461b5049896646ea821c3ff07a615b4b3781c6a07300a416182bf014a49821e2c029081a0a6418382d5228206fc1e295c9004e5a64b005037877e0ec419c502984ce0aac8715025805202f4883500980520314979460180521804afe435f80520d7c01b5007871a50ba801c4f9212d3ff63d88fcb87a6579a7a4c40f02f60e34a2a4f4181f25672782c3ff1bb512a685584a921293c0620894b69dfb166c2174d7584d235d277cc2651a193bd606582bc9de71a6cb844eefa59a1fca392c72504c6099c12791049dd3040416f4ee58a465642771c56b1db71fb429194dc9db31a74b904ebb834e066c28944a989523f2275bd61d27d53ac61f393ea899700747108e19099638c2751c01d055a4142737c3c71cdd3a5e1c892ce9d23099412782671e913a3677a812a9d0f0e449064e7da6720ce273dc3e5241539de2f2803d04ce4ffa217c0f9085d39c6058812a9cdf007415f4e6d87ba0abc0e34e69803a0f1c1da82be9caf148c85d4e2f860e53f2709c46b1eb9378694584169b83168c6ddd4cf0fe536de87f824f224536b62be84ec9b4b0e2420f4da18d6626043584d9d803a50426ccc2870c7d361e2b88d838d3e47c26bec3f50e1935ceaf4950309ad0b2e18282ca9ae303347364d6583e2401a6b0c57f1aab1c4c33295569a9b19947114d498e261fe26a2d1e32b7d34be1fa81d493b70f8c4ed4d1d8b0a558a68bc3ef067934568398f1f08d641e2672c45f1e510d4e18283770d7e0d4a66fd0d904b23cf25a1c39708451ef63de8d9a93b70c1c1c4833c922f0c1c1c4840706c92426824972a90831fcc8e594d890670a1c10f482d860a53ea410c2b72051205e133824f2225201e2cb850e8fa7102c94847c787720af23e1c409257d1efe144863e8f6b17b440b473d8946190439e477b85563d022b1c2ad0ac51d2620895988e7b185439e47378a9246e236ad3b909a91b46b42846908fe11d48a945d588b6119c7b045cfa67a1132266c4731edd10c62c784032b0510be20881ea805310bc3689085122e1b44014843108ba429a218c6d108624252014c431212a42c4266845f0baa173c31f867f049a1a048558f2521520a2414382810bd641d48289063007a01a466f80288da3245c2ea85cf0e6e18fc48b87370daa10c4217867f0d021dec238845921363c8c84e85eb05120a1c8398749007a0ab436880288ef7093439b8431085e) (ReplayFast.packedGroup 6 0x180614c924f05b6481c30082bc92270594486d1c7236923c63af91cb27fa47ac37e48e7a38e4a3a463c69d07025c7245dc571027e35ca15cc2b505720f2a451c2592665011e018847100b65782014c0a5008e00a244bc1eb075a074a419cd532936126a412c33f1aa656a240fc5790b320fd48dc94a72b564ac40f480a50051207614c8c332439154602b8550903701dc93248199ace4b5ca4b47fba15e3f5408a8f308f6f15a42d347b3a7fa24343a047638aee16da099c17502fe4092014c0290265052601481488e7b00a4b5f46cf8052499a32ac0291d81194e01496948c9b00a476f418b8052062a163c029058d057e014815e8c3300a477645df80523aba2e3c0291de1158e0148d3c8ac300a43d9455d805234a22a7c0290ec5142e014952e89cb00a470f418d80520632265c02924a1129e0148652894300a432a444b805256920a5c029029510d60149520877b00a46fe435180524ba2180c02925b50b96014928c847700a42ef40278052009a114c4711b0101f608a823a80c70134a09402b808620ca012ce0d004a08a403182e5060200ac228802b077a0f0c1b2861906a201f421a8ed708de3a6a21ac43508de371a21ac07d1b1d0d4601583bd07860d9430c932480570f0c1da84a70c6a00ac99386f3077a106c0ce86cf06ca4c9436486cb0b924c4c95a430185ca08a431a8025003a0a34012822906020b96114925b06a2129c1a882290c6a009400e829505c90d46706802500c608a400e83b5077a0f0c21a841b0d9e068c19c853506a110d692d8deb08c637ba1b0c4bb048715bca9a40b7a6fa0da4121406380c608a401280b70de6155c2ae91031b0902de92d80638452112c0318229004a007422586f11c1a0ed41e18d85086a02dc819833925f902de00e80b70dca340c7108e490bce00bc6e18ebe816f00747358e1519ea38e4730861100b602dc1b08e750cfa1282180c30116bd112e1148dcd077a009400e82290c6a0a3418083c3089606541b28b411b5237641a48dde8897009400e83b507860ce4599844b0a151136a59850e845b155c2ae822d1e59112e379854f0de2157435986b50c06139a12fc6b525fa139a114cdf9004a383400e86f5078e158437983b50a9e1bc426585632bbe08a434082bf09ca097c225844d0a164e2424b444d803a0f1c1da82bf16662c44226847108ca171c1568e1926c638722e3ce8f26c63ab2272c0292d464fca225c25f003a33d467687fb1a86344212fc01d04be33d41318cec84bf0074132826f1c2908a67068025045218f437886f30ac6577c11485f90bea19fc225925b04bd112e00e83c7076a0afc37985570aba112c12f910309ca39947538e1d1d024acc75944e58aba153c272801d0b8e193470a8ced1c4238c470c826f00ba5212326c6f1055a2e2458b8cab04c639e2114c0290dea1bcc11445638052007437a86f3076a0f0c19d96c91cfa08a62b1961f0bbe189431088c70c7608a455b8cfc8ac7175cb7944cb9bf2383401283bd076a106c2b183bd0de2383401283b508361c6426585f9008a14d422144cb9c1a1a0426545638aae153c2d986ce8a1700742858e151c620c746c5450ba5760c6c18f8d90896f32d45358c39242a32b21cac62505024e0208dcd890f6e046a077c05b2b8d01f637986f10c064e6a031c81f08fa11fc75f402b97be338a012ce0d0de6155c1de854f0de2157444b802b008a00942ff95150342069c2d984e90d66470436740258052225c015804500fa15842a7850b00c609f440e80250939018e285807d112e206c45183c7077a018c16482dd05b6521c5db82ad1dce3ab472785e7096d018e03e88970056206c326873d0a16228c07788190ac60e5403182cd25b22dec1568eac80c7045c7268e4100c612949ec48199af20ab45db473d8a1601f4015881b078e155c1de806f00da01ac0f682db0c9a2d7c0488d590ac6045c412464d84ce093c72645639d8639142f3864c8a1701f444b802b1036228c1e38557077a158c037807100da01ac39e81ed05b6023c40c82cd11761134156850b1d5922ee5be898b01be2a7a40cc8191aed158e03e802b034e158a40ccd6f08c635aa39ece4d1c82118c7224563813e0e568f4868281df0e542ab83bd0246158a015c897114601f4706801d00561cf440c88bb20a238947148ced1c3a11f42f082731b7a2c5c3418803051e4aa46ca80ef1ab922ee45d8ec31dce341c755811f0bda099424cc4650931206639e88a3092a19f440c88bb1d86341c6a08eab1dd609947dc48bb894e2eda40cc01d11751cf600e873d092a19f440c88bba0a238946768e1d1a4e38b41398fb890330aac6a08d3b19ba34dc08f8d8c8e7b007422687fb023e1cf47148ee71b1a3ab239ec7fb023e00741568e251c3a11f413985e1103236f2077c6f50c560b6433c402b912e01f4706801d005603bc3fd873d1c4a0ab477347fb803a33b41568d088e7b383403e8897005603bc226801d08fa1cf471485e7005e370c627473d889a11f400e85e1055a496c708864d0d06521c6ae444d9d463b12077c445003a113439e90511a02099c01780ef0ff51cf6015873d290e1a0a39ec44d003a228c015873d19da099c92d8ce1003a0f1c1de828f05b63f7c678473d88fa047c4c98683290e04b2226c02b003a1bd47128ec31dce341c2f6811f04ca)))) (q (q (ReplayFast.packedGroup 6 0x5ac6554845914e0ba445f48378a521eda3dfc58f0ada105cb7f87ab0162471c0ee80db02511e8e2b585a68ac324c446a89330ad61a749af442183f207ec208884481db161c6974037806e102445888c305ce225407682eb10c103b604d80ec8833163c8a14387852e20da059c69d11bd00de012945d0ac2108405980370832192434485d70ba21efa01bc0370ac207ec0fe83cb03ee0ab46e7403781660e5c05984210ba207e400a81fb003617740fe8387079600dc43b86b302460b6c44c88ab1caa0b346bf43878ba2177420c86b311560e1c1cd888e870f07e40fb8db6816722c420d80b303ee07e4392824d113502ce210856107c60f9c44a85dd2c62577c00a81f7004202cc434886d0f46026c06c40b391be00540fb802104a203643d1884d01660e1a3d1c2af055a3eea210c56110ca10841f180ed116a17440fc85dd03ee1acc3d1888f055a43fa45ac1f903ee22ac68882ad1e7e096486d4421884221962b081fb03fa21941e581f703f233bc6e782ad01da223a432c41910ca07dc0fc87252d46226e2eb85d10c7d224646e869d11a5219620c96a311291e8e3d18cde908b03e416d45618006482446785608ef7434c12d90f28e0343ec12d90d88ac30f8c38081f903f607dc953877b1136158482b867b05ce0b7445a4561913607dc0fc92a7002a07ec011824f05560b9c8338fa1116a19ec2b0477b83ee07e495385d103f61774359877b0d3a22ac10090570cf60b9c16e88c08ef707e40fb906b049e4162380c3e707c617442ee81f70e02211443288911126223c359869d0ef521161f383e3073607e400a81fb0bba07dc0109631084622f4aef868101b2048c83d905720ce430c16d8fcf06360b3445a477b8ef64162380c0ed07ce0f8c1e6884510ca2244449857311b21d9441f869d0e012366449857326b6071a467c0032412233c1f380150042042c06c969c81db07e40fb80ec919f0f9c1f181f903ee233c46c89110e4a33e443288912c66224a488c10b002a008406c88bc91b30f9c1f185d10bba07dc20c81a10d66236417a900f1135236600a80210216036467c8d28919f0f9c00a802102160364467963108323ed408e90b0919f0f9c00a8021021603641f18289117b108c34085dd03ee3ebc83d90571a06577c44d831b21852206080929490db1a744364877802a006c01081b901b200da43ac8d90d3a24e2426c85d0d3a21323e8c66f07e65ab23d1c265049e3d323c1c1011f51138e1f286672d5913862bb94e484a3026cb51414987fe222a07fc1f903fa07dc69d81490d320944270836501fe065419f40ff81fe237a270c0ff02921a6469d81f72dc6237a22bc1b90de20fd490443879f3e0c6c7d140ff9a76042c0fc801b03fa00843e881011a7607f40fc81490fa203fc20681fb05b503fe0fb810b01fe0e1c440887501be22f21c3cfc506363f02128c2511a765a8a0e5c8cf0d3a24420a4cd3b125205240e58407081e103408580ff075a0e1c08581f9002a00840e88456870f042c07f83ad070e17440fc80150bba008435b815108af03647d08d2b1f310e1e08580ff0ba200542ee81fd03ee008419c86b3243e03647cf8fa31f323e7418c88768397052469d8251049a24a408585d103f200540fd85dd03fa07dc010834506ce0d940e580d91a463e7c7d08d211f464ecc1c384e109ba3e747d287470ee2041c9a784571f4d0e1e494810b002a00840a481cb01b234840fd85dd0ba2348c1a282511a7607f40fc836706ca4ecc7d18fa103ee3e7c1268fab09c63e7418c818303660db47d3934f0efe1e0c93687a31b2e0bdc1c344e38992138c7d28195007a17cc78384751baa4d720e5c1f91a7607f41b385d10bba072c3788da0839706e42e8801503f6006c0fe80210ca60f2c1fa92fe829334ec494810b002a07ec00d81fd03ee00847d88e0120fa380c82c80d91a02052469b83cb0396402c18c8cfd113534de0fc906b081e103469b487790ee037445a4d3b8726094269bc0ff1fa634ae42582cd117134662b596aa9157226c34e88aa99fb0bdc4654251821624a468c8251111e0e4417c88a084a3223c1288cfd002a008406c888f1a562284a02837f113534060dc8d009a57101ca3f425183f207dc7cf8fa104a23e8a694c891112617442ee86b30d3a3ec2693c69d20b1346617a88949a23224434e88929103037407088809a0f163c2ca8cc2925322c40598929016258dcb4e886f03424f92494c9291161340e15782ab20ad24a649480b310dd24a6058954d2aea488c6818d0711bb237434f89289a0f02c4aba954d06e207e40fe87d10216006c0fb80211a0e344478d810d02023f02688c1f903fa16149f281d3032a34361d683649a0f0c6c469c69b11a5340e058954d0ba2177491195750d7207dc15590589a03101c1f3920899fb07e40fb904b049e417a67cc88f0166219267ac6ad239933c631193a899db08c489d4ce38baa3d6a670c2e12a1e186266ec16b06ee1afc20191dc9957147ca2b4c4fa82a076a619c27927012fe6183838d06792f7e22394c48db341fc83b86d920f1239e20892b0895b1644258844709591966473875c85430a8432c4bb1882203e40f24b27a3924a3a58cc5f724812a7e1f3857b294e2a7c8dc4b0f83d64f8c2b14ab98b161eda55bc1390d3e135a54fd63f0052357a4c9d3b909ad) (q (ReplayFast.packedGroup 6 0x3f540238f31049e185c6b98d4b1f6600fc0919401100242fa6b9c0ef2142011c798807108de35ca67fc0471e6203bc8508071215e33fc6b9d269217d35be96a90c8808f35cc85f8d6f212203bc8508d750226011a6b9cd6f212217cc01784771ae535be02d80ef2142093c6b790bf1afe4ccc6b390c9290e3f526bfc02f0efe49b4679ccf30f6a35e67d98495218935be017805b049e35bc6bc8fd5059a154439a873324da041c3da822b218a16f424a943d1f6535e60778d77a8a642826b7c0ef214235bc6bad4531fa935be6b790b908f642ba6b7c11301de42842fc8623005e093c9a8927f201a40bc6d887351be249b46a6cd4d2191011e12785f3008e42ba511c471215d03be0778a231e6211948574a2381de288c8488d6b88b242ba511cd6b0bf203bc02284430992093c8578461217206749939389205e432c806803902621dda077c0ef14463cc2077d0af005e35ac1279285023e4324077873524da35326b5d0bf0bce35ac6b78f31005e35ce6e190ae9adf35ac511ca23215d35ae85f8463215d3576083943f1ace3f52511c61d049e4b647ea8d5d217e179c6de8a23100650fc7d94d5fa066432a6aec24f250a3566864867f219d35363da867b2189350694290ae9003093c9cb880100da067404e90b9051206546a0907e9003428412788010512069c85c8d458a260adc5ad4801a05e093c83f88010efe350e91e8d809a83505c8064d3d80e207fc1119397217e02742f38839051a066c032902e9a771b8483f4d378dca42e2697c6e520fd046e08d8d751f6600a48064d2b8ae204fc26b4d298ad61a7441587ec9a470fd4b6e4d218bee17d43834d1187221b2a680c331286133f6098834d02dd288e1338a2299f31e7424d4cf58a66068c9f886c68c0310341d7830d061e10d430049838702138a396c875024215a42b6872d142a559c4c1472d8e5a048467b89888573007415c4b458a6233d2432c40310c9018e00e8062962f04fc6c345d588d21752349c46f0d25284e02d93a494230074a3a48a3803a519240fc05b1145115e22b881e84930fbc124490b88c63652464c5f725fd0f1e1dc83c691830074a10402b8bf600aa32dc65b1ccd157610b855c9127088c5a24891876e3a62443c59123a11db601a8e168b8f0e6495043c7878e171a3a5c4af0b551cb62b68a1a8a7b101c485412196c621d4a2e8b5701be12cc4488875110e14e429e83ff1bb639cc3b6815324aa1d2c39680ed095602c409082f708d22c5a443c8750ada284c4438a111e0922462b48b6a910f517450748758ad62dd2426c2991cb1138e6f085a686f30c340ba92fa857b033c97141cb9162138c0e588b103f607dc42696ad058246fc1f983f10162237c15e837912010af646f80b1057a0bc41fe80cf10de21742b983812dfd0af643782bd1181213633388b083fb1bc4b2641cb839607f4482437990d60af62b995f70e8107f627188b0839722c40fb8379039610840fe88a502920af41b8825111290af61e981f703f633ac20b87ad273a2244449888701361efa0fec1f703f633ac43741cb86f20af40fc81fb0bba07f40fb88a50892199c40e96ad237e0eb446f9507112a592c67c96310cfe577c464913d229a21d442684b5039533e646f8449082a175c2e881f9003617740fb87190d66566482e906f201e492c0cb81a1034a428c8188f33217600bc6d542bd83f607dc1f880d7057933be1cc88bc86f30be443081fb03ee33ac1bc83d310dd0de6210888b03ee07ec67581f706f221bcadf88a50f5a4e744a04ceb87e23bd21bcc1f903ee0de412b826306fe23b47088e0f05aa237a102c03519d60812433c3d107a6219a66fd06919bd24861278267223d229e43082c5858a33b4482488186e60c14b2c42c585ee0b141fa88b10cca5ab2162c1f7058a22944408ced124223fc17b88a6914b0fcc6a642c5821622fc67682c519de229407096b71171229647a82f7114933be162810b003607dc010866302063f3c7e08f99056222c2162c1fb03ee0fcc33282c499db138c01b4cdf9f860b3c7e84cab8ada5bfa490c8b110de563c4904881910224e61fa88a0926b46f401b492d87fa230a440c92d0e2215e4085801b004216dc2cc8880925b042c45fc01500421f4406c48a18e221c32288c19b034e1442448c44912711ae648888bf07c622820b1c8df004600540b1886f112217442ee86b92c9224b2499c5972a4923261c0837b1191112622489318aee5582494d39d0ed124461f588be91bb12ec45d48d5871633b2425d507109522fe0fe81f706b70cec1ad8338889321bc45f8448917b07f40fb88bc917f17742eb86c7128223540fc81fd03ee0dc41c08367117e237a46ac57303f607dc46e88b112221d7c8e5874128da1fb4058864911aa237a488c3d30f5a56fca6b888a91bb0f4c17b8861055e1eb4adf841711160ff4a5e88c2855f1d7c8e58741055e51b2224c5dd0bae1b1c43783d303fa07dc4a0893511da23742b983fb0d7e3f2cb7f844910d21eb434c869d0ebe237c9fe813906820fac45882b120b523761bd88ec91b315d429a92ee91ab0fac16248d3849e099c88e48cf8ade1a6c28f971c917f0eb445ec33902b24fda45ac56b11570f541c08d450fd9226e2b5886d113348dcb55488f9a063ebc43bc2af055a3e7a436c56b26bd21a6a3c841690cb) (ReplayFast.packedGroup 6 0x18ca39807521961fec2f793fb0109021e1328041215e0154817805900564244238803109e2021c7ea93f52192047c67d93b52141021e015909108e200c408a80870e6a48f41144055808213c4312807900aa492c85040559c0a01e4031905b250641fc137802b212242bc23881f900ba046c0b68fd48083010402a90af00564244020946120b617cc01e9283205e01642388265023e57820b6d0af022a036c015909108e201fc11140418056424483f80411e6205b485787fb08e209bc111c12d12fd05b60208f3120fe09bc857808da7ea43240159091006211c408f8cfb02d9022634090ce8083065403795cf0c4a4e04206942f06d201040fc806f0c4a4e0418680272b9e3814460905b034642e401590911fae03cc300816d088a116c2898b5b186a08045d9402b81123cc404690bf00564ddc836402b844600ac04690bf271242e40448f3104ee065415b8513205e011c82d946120fe095c4494277811a42fc0448f3104b30a1c0f1422381123cc49cb808d217d0226015808d217e4e24044905b28c242e483f903304071b8c8654089811a42fc04490a1272a022a044c2650056023485f9389217211a402e802f040640bc04487350e6649b495493ad0c2a3532101c04720da00ac04690bf271242e4941907f1abe17c40178dcb063609a4a3b41e3808e416a083d02f00523f52046c02b2066432c370907f005640cc86581a50dbe42e2045c04720d901560d08f30805b496c836402b811a428401590bf215e118c01590bf005a022c03e93272196178c04690a10c1e015431c407d84e203ba02ac07d20b6181c016808b256a132402a8fd500d6014480688050e9e041c10f809d033a0c54091902f1f6604c40f0c0330281041e01590bf005a022c99390cb00fa416c1418d3a811700ac85f802d217201f482d808b084a041a045c08b217d041e36f90ca811b00b403e810720b500b602a8fd5005642fc8068f31005a02340f090a103c611f485741e3a0da3cc485f834303c618a486441e19e620234836802b217e09cc806802d08d642bc9428dc3219217840f090c483c7184402d82cf107236cc2f08d78811b00ac85f900d005a023486281e32142203408f90ae83c70154aeb8fd4811b023486481e18cfa433a046c02b217e09cc806802d00fa416c702860b011a115440590af08fa047c67d86392142178c50890cb04ee41fc37294372171023601590bf215e09cc23e975280fb01547ea802b201a00e4023906d217e01f493688052bae4284041c08d215d01f61338cf280ab01f482d802b217e403401c804720da020c7d9805502db496c850408384ce179c08780a10556081202ac267092a43143da87712552015203ec02b217e4034041802d1e6201f406d81e08107036c0418f3102da078613c843b0c1a04aa0b6c0831e6200ac85f807da0da359c3c287c500fa041e01590bf0c0e014428a810720fe05b42288d3682db41fc01590bf0dc2432c99381ac820f01c4141819b043a087cb4f830906a20caca6d40838056020c85f408b9a5e42e2041c273292e1ccc954881920da496c03ed0a100ab242c857402ba01a00ac7ea805521424e5c798802d02264e54836804704b2416c028926928d201ec264902f0262379c6d8907f0e6a0a143a793b72bf1015685785f900fa187c02a937720da011c6cc905a80ab40340158fd5022e129403e861f1e6200b4232878b20da022c83f826f1a66015439a85bd035249b4041408b84fe4d82041ce0500f24a0c451907f20b6098ca1c407d80563f5408b84a500fa17e4041828126d1020e7ea84a5022e3cc4096846513ad01f67ea90c905a241b416f8047134a416c096812b050e183202ac46500f900ae806802b00e601ac03b8075205e3cc4850906d008e416c016813100aa003c12c94690992020c83f828526c257e430f831521920504a2893328107022c857402ba01a3814041905b114641b401582871e6200b4857811f1be23562015c08320b6014401590b91c0a228c93490a1283e57e47db90af07d641b48648107243a0a64208866729b64baca134107859e128c5fb8b2908ca095c79880ef834e41fa015d2692142020c82d802b1e623814451906d04b24034016805b0a3238246d594a108d240bc27880890e66041c40f90c904b2016c0448733020e4d3c1a28d7b05924e340f181e10cf601440778285036503be0838d7b0592507cafc83eb01de4db4745816c81df0fac09780f105661952015ce05114641b402882871aa24e5c01591fb214251a41f590af08c203bc0cd830906a2536a077d397214241fc12b8d411f6e4322041d0af201a011c83680390bf203bc85c93771e62099408f95f104fe41fc18c822309ba110c0258fb30556080c3ba87790e86020a111d00d1e62432c6fb805d03524dc485040ef808e41b407782231e620a04a0342238a3201fc132811f08f625fc13f81b281df042c9bb8f31025e099424a9395218a42842f682ad0931011e07790a1008e3cc49cb90bf05fa3f54a4390c9059e088c085812320523eca111c8012122011c79880ef21420bf47ea9487219242bc9cb90bf008a01c40ff8223078234f423c90b885fb011c79880ef214220048489397217e42bc12782cd1ace413408b87811f661e3424a82fd055a4312400d0af19fe3f5407790a11002521c864480199fe))) (q (ReplayFast.packedGroup 6 0x1acc0118941016603fa0a4c69d119503fe49a81f7219a41640e582ab055a0a8c1ef8fb121861bec07f8681107e052406696310f625a3442a402391da175c2ee86c9000225042e886b303f2006c01180b3219a058c38c819303c715ecab04163a0d60d3c816403799da078c44a8163006e11241119579114d088e22487d110ce005401080b101b2094404d8371025a21bc06d816d2dfe105c29c87ab238e0774445403782c6225401b886b112a07dc48083e1044602c43a08765107e47f48ec94cd11be1a6447b83992639088e48081f704460e6435c825110ee3af442a4223920217442ee81f711961acc34e90591f620aac0e54163920a088c0f1889503f207dc0b1828d04a208a408d886f10ba216c42188b511be22f448883ad109508a60fb82c50fa222fc4248877045209cc3408fae82c721bc49e83d307320dc42e885dd0ada105c3d687af0ebe472c3ed91b72d5604e412c86b302c61584133c4bf0a624e6212cc2c510c215b4b7f80b12af1088e0f18895120a21bc11187d1116209cc3e8826704b109ce0fb86631a05096600a81f7004209647cf42678fa2005401082ab055a198c7d7825981b20944210837119562112114c1f720ba072c1568663218d088e0fb8719128241740e582ab055a4912102c6bf000100de3e88037058a2154128839311ca0e64465830501360dc42bc812d2ac2036c47d950b02da21f2101c5350575078e0f18203040a0fec4764205806e2412101c03701fe05264828149125a108443041e38546072a0b6c5990229046e17b81ca822b15e49834107a1ae041c88d82531f19041e13682551e9503be1f68490811b1df488490e104a63d62045c92120b902262b59048810f15aca6e94d8810b12d429685aa8107471c20c407d8706437a031c3ed19dd017620881fc80b7083c71140559aa6013427540478d0e190c344403b8526010c14640318dde1b02015c13100be1c6a002c05f01421c82000c005217e00ac848800108de42ba016c73703d1000600290bf005642440008f310062347c4028735005642440008f310062001485f85e504e64e9c2a890c91faa521c01d90a0800300ac8488005217e179401690a1008e0004402803b9b7a42ba000c02b21220154000906d00b6068c806803b000a42fc2f2880f247a49b421c8d6d0992432c077806f0056424400290bf0bca381494c905b219e010c302821d1b3a0a8c315969321921bdc381864b2189016e000906d005a428400290bf0056424413c905b1a8620140414055800a42fc000906d2172015413e8d2e80ab42e40238005217e00b46a2819b1a5d011e00290bf008e099c82d4047805a001485f802b04e201f483f90b9084a066c0d082b709d607c42898ca8805b00040164041861a556a000c005217e096c00090a1215e001485f8611005642442f28dbd100636e46ae8fb2800301040008fd4808300ac8488005217e179403088391add000600290bf0c2200ac84885e5290e432441c800127fd0016002906d03c6011c798805b2172069c0238f3100b642e40ce902f00820154002906d20fe0dac1a482571681016e02d900d28c2017202dd0af00b6187c86480471e624e5c8508041000a41b4015909109464b843e0923d2655017683f805528e6080a02dc055289501060208055808e3cc4002825920d90106020905b005642442fd94491ad64282023c00520da00ac848805520fe016c22f90a1008e416c2fd95da80b7015483f800520da016c020905b0bf60a1440f87e32191016e002906d03c61e1422a877f247a0014836805520fe00ac8489461050a40346b690cb2b96284c7d94055800a41b402d802b212200c412e805d00aa1cec3c2405d80564244018800520da117c23a90a121724dc4a29805d205d0156002906d04ba016c015909100624e7c02a405d9bce3f5202ac00520da0154862867b103e432202ac02b212200c42f584368083022c002c02b212200141408f3114460104806802b2122001413d905b0be60a04798827f20fe09340fc8055214201743b68fb300c6350c39a40638056424401885510792041a02ac02b212200141408f31006209fc83f827b20b6015439a926d0c36022486240558056424400282811e6200c412685511ae901060159091000a0a04798803104fe41fc13d905b049a01043bc8455292e3f546bb845f1a6501061348746800b001479890af00aa010483f826f011a42bc0028055008241fc798826f00564244238822280ab42bc08f8f30808300147989283205e0164015909108e20104806803b0c4a021439a923d1ada021a002c02b21220104806803b1c0a230482d8055000a3f547d990af022200ac84880a10be60aacaf582050e86098c3dc907f1b12069c23690b8800b01547d98e051182416c03793f5219242bc155802b21220474002811480ab00fc02a81231fad01567ea806f215e018c02a8115a4d2428202ad02f00be00ac8488e051182416c2f9862527020d14020900d088a116408a90b9034e015208ac2b70ea5015670288c120b60104806862520fe0154043d31f2195018e01590911c0a230482d862527020104806928320fe52648508459033a42e4131941680ab00ac848845904c61d12020c04109e2015479881a3138242e40ca82b680ab42bc01590911c0a01fc018847100aa40bc02c808720b6) (q (ReplayFast.packedGroup 6 0x158c307c529125d16f629185bc8ac7355c48381d1079a054c2b586ed0a3210b4215860f036e163c1ff85630fca05943d5968d0359183e0e883ad0c1e566444646398b1619ea307c523126d17c60e89575075e0eb406280b90955170668e80cd0b0a595c0a1860e8b7b14a449245399b76169a224c53127a50f06213842d0ad21b543db40d790e211241e0894328ba241c06b85bc889700540f443c1926e16bc29c888d0b3615ac2e088630896241c1e0892f0be25014470444b8aa2112c497898111c117062cd842f118a1e444838551125e35a417488b2889715ac2e285c30b821a7446383810fda112c360883b107a1fac39587db10121bac2d582f9096a18e235cc42d085606dc2c793de8cf7163448d45e38b1a248a2ded56710c514e62c785bc8893112443844d582ea05fc16344ab8d2e160413981e48893153c2c2844919ee03348f081d324463474b2b83af075a050c30784ab110a24ec2f1892711b606dc29c44ab827212ac26a89428c1f074c1d6858103ca225c0bc860f04e5160607a85808c9756741d3858181e2009a26ac42d1106090c43c44ab8b1604e42788429036e16f449585811bd237cc27e8199034a5c9c4754449889216bc2c584d5095616f60db86e0895713540eb84ab1aae16bc42f890307fe247c25985bc89ab250c25592551aae16bc2c584f10dda15ac43184d510fe0bdc43944d583a2595caba83ad018209cc33d81e4895716bc2c5864b09aa12ac42c94050d72213a255c92f0b5e162c32584d50ad6162c2c28427085a10a421591bd280a595c37286b9119a21e47ff92310272030425588d08dcb15ac2f882f711391356444892b10be46f445684d505ee240a26ad6570ad21614213842d085210ac7ff92310272030448f84ab89aa09cc25987d51fc2490c06d84aa8c9716bc372892b0c96217a27ec42d085213f2325c569036e162c37783a90c961fc48e38e73123d192e32585a48ddf15a42c5842d08564f7a372c1b70b161b86215842d0dda15ac9ef46df882209640f246b98ade17c22f1c54f0b22247229cc6ed084e10b4215856f0d4214e2224d45d08911606213842d085615a42f144498a9e24fc483953706ab24bc2c58427085a15a441b835507421fcc36b96a6830b0e9c207858103ca07ac0c28555058e112432143a781ea565a1d0c42d0856169c1d387f107460e843f2467b885a10a421593df10363792329c56b11321fb206bc3f50cc60bdc17888b3118a035c903464d8d324f2a1d3c42d0856138c1d383a927bd192e259891e8c87052c9bf460f8aaa11221e0c3e708160f0228ac0712dde14521aac42d085259dc91c8ab8844b08941aa45af927e153e30787170b72146430785af0aee16dc2c48599111a06dca2e854f128516be2d78907125e14d430fc7170b71186e9fe85732645183e48385af9262245421489370a4a16bc8529097089e40443118f2708fa42ca2d7c577122a187c2aa85af0a6a24bc30d89430cc6183c917461f922a15dc2db87111286186c29a892e8bbb177449b461b8a56154230cc1fb004e10fc2734023acae008a27ec16b1c964a1c27e460fad7a1c1c305c04b23a5181e2bb92ee8b7b22242de891e8c0336fc28745b58af216d22f8c427085a536435092b88bcb179449745bd81be16f22f7c69f216d16d638885b48bcb14ac48a45e3a86613522f0c69f1175177647786cb0409175e38b96288ba316642bd85b68b7b10a4215859524ba07722b1c1b7085a10ac2a3876f03b515861ea95be8abb1f9477f4551884e10b434d856f25721dca2a7c56f084e10b421586ed0d3614e6a6487e68a17166ca7744eb902e1dea272c25903d9132e16d8976894f45247c9825d223d129614c83af061a0afc9038049004d12861838d168933037c0ec815d29a91156215842d0e45070e8fb81c288a341c483c845d20e5112e1ea8e6326bd11261639329015d11160a182c688731bdc18a869d0d6a41f221bc40d071e55ba21ac5ab0b52163c2948b02884b05ecace81a901e203d40fd44218cce48b21e4d7050fe50f1688c834f2081089e14f80ae80c30dd4a884029859a01841134015802a00a2099c01502650f0600a8b0e8657005454f42fd802a0f12172c01520710b1e00a9008858b005481242bb802a1cf213bc0150c99062e00a818a84e70054163415f802a057a12cc0150c31094600a8562847700542ae4229802a142a111c01509c9063600a818c83f7005426541f9802a129a0fbc0150941072e00a844a829700540a54163802a10d20a4c0150a9d046e00a882281ff005417240b3802a08ea013c015004d018e0329354806f014468040238aee16cc2aa8cf7019a545c2704015802a09342eb85d103f207dc31f92a68043160cb134015806e008c0b18014803715ac296858d095e370200ac0370046018c05989350b3e072c07f885505d622e420888f5096624d400a81fb0036008438c811b1c1a194a08dc9010ba217743598149233d03fe08d88608167008c01b893501fe23fc059811b10b502ce0fd81f719d610840594163926a10840e5890505d2230a07fc895006e008c2bd93cd01fe0eb48dc81a503f207dc14581a3279903fe2cc81f903ee07a4977929d033a0a2a059c84511fd008e0118063806e0fd42e885dd2a6e55a435b94948047225401b8063112a00dc49a85d10bba) (ReplayFast.packedGroup 6 0x2f2c1758c0e8107178c04185bd0816470c30787711471183e1758bce8bc716f41f3920b010510b666a91bd021e27b4216954907ca32fc37285e2885b46f408789ed0b86183c2168b068c1f39ec2e1442d982629fc20c8779085a1da22e1c6c1182508ee2c68086821f27b411d85c3021e183c17b8a2915561c0c5e5410f8476170c4f6861b0cae043c53d8b0519761eec1ff8c491ce61da48e387ab0edf0f548f295be821f0be42b5876f07fe5cd4087966f0e8229ba3b7ca03152e2bdc044876f0fe5195e64a8a5d190a15ac04487f32396484c1f586568c3727b43be8c9517de186c571477d85e228e46078abd0e0715cc08e45c3847627b42e18c9905ee2aac5e58bbb0ad65cd22e1c84d0f8108ee4f687d10b8608ec30782f705f228a45e58b1b177602243f987fd23961ec48fe8fcb171a4a94381460f992a2e9c52e958f190908ee30782f919aa0a6420881bb14fe08ec3338b6f2c5e32fc04487f32396484c9ce886d075e083c34c87a72c961a5c3658ce125da088a11dc31507d61b9411d45e38ad629bc2f192372091183e3be8c948b87183c2e18b8105e22e9a2e1c7e305e20be451c8c0f165615cc60190490fe6472c2e1939c8fc72fbc52e82ef16a23254642856b20921fcc8e5939d041647f461447d193da1f443eac2f719311f463e08bcf0f8b104414c83f101a200b436f825904e651140f5402d82e6050c01647c18df627b23dcc3d9038d180e30190f88f670eb4745415782ae06b23d3cc4d0d42332a3c6c7db20911e2e31e81ed2b651c0e632958f173103461f880d0805700ac9b946d58ad610248e087030fe61d7c8e585e31c761b523c0c5852466595c7ff80c1028609cc36f477d8ad61ccc6428c290ef736ec824415da0920574a754771970257945eb408381062af45c0858f07be0f046048d57147256442e2c52d17f5020e2b5877b0ee21714041477b94fe50143bcc56b160e3134af984188eeb1d7c955476d881651fa2e2c4b30b8a2eec3b684188ee3163c2e240838b5256343f880831555170e10585c28edf472c9ce91fd04162b2a3b6d3572b3d1d6e13a8f4e8ea72d9490a8b368e8f0f7c1e0474593da0bdc5e744838866120a39dc73b160d1d0e37992788e7b04dc013473b9ce632fa39ac3ff160d00ae40887348013002401540058012001239cc0090f651cde0048e9e801b0024006471b80121c6a39ac0090fd11c76004871c8e6710440dd866707d60a6410b94271d2a39a406a822322823382269c43309a51c8e1fe8c128e430964ac346578fda30a211dcc3d16c20fac11d820b0cae388a37dc6fb19311c0e8248cbe8df70bc460946e18dc229fa377d5c300011b9690987f301111b8665f958f179d1b563f68b8c8d830bbc5b746b98b1a32fa31cc56d14f9186e20c91c70fe20224642411da086043e087811d2d11183e17b8b248bcb47f462645e38fda29122eed2130fe5171655e82eb1555170e3f68bd68b7b16f45c082f5165516f617582ef163516be1d78f348aa3104447381e902e609622a3c22909491446203838f28fd140e2c38d5486b70fac105830706b513f62968455ace220f2216c20b273910ae155905c884f487c0a192232b561b7c06082728783533491b883685a71d7c16943a9a38e0e8e3d587f1106a105c3d186e310d90e861bd84e286ab1a649cc42d380120f842b993fd038e04c4019944080ab0864a58805481af15cc3ae88351cda51b2005c71705a500262d785e3001617940048907125e15444a1860f11c2035c2d7856d084e10b441b83c107421fcc09c837106f61f5c47785bd09a5002e2d7800b07460d5406b8009120e0f4c2d7856d036a10b421593df0b4e0e843fe83a906f61b52214d28b2bcd0e8e2f185ae86ab250c2d785e30dda035c2d7856d036a10b421593df0a32035c1f086ed0b5e15b40da842d08561f9430d875d106a04e43a091d90dfe02c434c864926d500c67fe87fc801300244468d47126e18e406b85af0ada06d421684290856148c2ee93df2b3a206c6f44009801216bc2c780d70ada06d4216842b12861bb41f0861b0a8e1e9c22a86b902721d9441e87f30a32071c8ec86ff01621a6489f864926d624ba004c355001214c406b85af0ada00c46f986b8806316bc005c52d1229002606b85af0ada00c400483a3001500c606b85af0ada0ea4005c5e50d7100262f283550b5e163c06b856d08521ae42d395d521aa1fcc3af81c7038a37cc6f485030a0a14042788e07006237742148de9001600242888ce9021a13f40b7834f24b6375a27ec4291bd217142e187590eae209c39c86c11b620d141a7824d2476375a018c0090b860d3467e875b00610d5627e86e106a916f634c84a086ab16bc2de890706aa24da27ec5af0b1e035c2b686e109fa23f437283a10a5a243a372c37b070223a412488d689fb1b842d7858f0a4613f406b856d0d720ea41d196ab0ffa1b563d8890711de583c36a46e18b5e163c49b852309fa14f447746d58492238231cc6390b5d186e06b81b5085a10ac30d460f81ae10b42f0454f87a605ac2c98c4e81af153c06b893e8beb17d435b444b8816166c22587d283db02649658093004d06362cd818d03d9035e06b88708ac70f3caf340d78ac6183c06b40d38182034c01345f58bee17d4691467b83a20eb4acc45638ac654dc4a1456381ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0e29484e288ab532c2948454865f14a453c423ba37a29c2003d1bd000e5c6411d89cb136625444e683d9095e16342d487f10fe6471c3af91cb038e57a405889cf2aba274c1f9832f12ce1b9440c423b800e08ec360c9e5095e277a2dfc969095e25aa27ec953095e255218ec9b5095e26da11dd1bd000e5c6411d858f07fe16a43fe87b12e265c642c785a90ffa1ec4b4480db07fe075c4da894d136e14b442583d301d6138c40b899d070a0a6441489788477001c4b9831d237a001c11d84fd065e46f4b3d85ab0fe61ff43af87b12bd2568c42244fdae3213f42c685a90fe61ff43f487b1097e158c2df85310c0116fe0c789c889fb278c4eb84fd23f90c768de8007047626d44b1852d0b561ff43d88fcb2b4626c211dd719129a25144a98955079e0e04296858d09c60fecb8a4007a37a001c11d84b3096a31dc575843514c908ee8de823b0b7e163c18e83f314c615b42d487f10fe6471c3af84190d820f640e380b10dca2fd2360c23b185d0c762c7831d0ada16a42b2c7f32396159218eca3d14c20c7452c45bf8476001c574423ba37a08ec1ff84350b7e16ac6ed87fd0e0629022dfc43507fe14b45328a3f1ce64724b89423ba37a001c11d83f3141215b41e985bf0b561fcc3fe875f0f62071c05886e515a2583c1fe8ac08b7f14b4579423b8476167c8de80070b7e11242b685ef20921fcc8e586c10a5a47f457846c18a5a2b122f7c52d15d516fe50389f913fe0c76aae9237011108ee00391bd047612cc25a8c7719422bac5328569023908ee8de87fb237a08ec18e84358ada047218ec3ff14e25cd46ed85690a5a299a11dc23b237a001c33283f3141215b421a87f30ebe5b4c058920705e22b0211dc59f0d6a16fc2cf91bd000e1c643b79673086a1fcc3af86670d6a433411d85ef2da646dc058882305824204a34831d20a6424a2f7c6b50d825a4458085ef159d1b0635a88030d8242da401c85923b220f43ed9049100616a211dca0113fa281c4ff89f90a4e08ea42cd6910d3614b457648558ad615b4530476f8ede213e2b5856d15091dbe2c797350b523104662876f14e1203e2b6856914b5043606e8bea800f1b2400384bf0b3606ec012859f065e14c40be86012622142c0c7862d29661c6493e810c865f06ec332857f07e61c3c298817d0bca0cba086d72509260432003c6c9000d1fee63c85ab0fe61d7c38fcc93185e57a45314007ab46001c9e596172b4217940be86650b36566c008834323a6145c2ad96bc800f167c35a80070b7f1fac38c90cc800f001c28c85ab0fe6472c3af91bd2ce6122c9af8773096f1a74623448b98a63344af48a84800f1ad42cf800718f21fac38c91ae800f46f40be967303ae0a8c278859f0cce122c38c84b70b5646ac82087f30ffa472c3d887fb068a001c3aa880f0b7e1dcc1788c0c891705f4333859b08224a44300871f109e0354245484fa4f60b02300c17d0b361804988405d85320172425d7131f962532424c52d1395210e31e8682896f14b425b47fbae1e1fec3b9971314923f2c61047fb8ff629dc7e58c688ff71fec9af476f8fe61ff43d8876e901b210c4f547e98ebe472c3f4880d12b227a4af489ba908b273c4ab8fcb1385210e4ad89bd242a27ca41cc95313b226d490a89dc904f209c41c845d19c920e684c84771e45209e841908908d63c82411c1a72c69207e68a804508a11d163a280c3004d20664d0928f1399205e4df89b112ca20461ff9712901b26e49af480b87e246e2404c58f2d0d201606e80df1801200e2c7852915e906460c88189004d200610591be8ff71fb41ea869b2bce30723f5d305185a1a6c61347e9939e274ca6c89b28fcf16344f247e58a9650b23f1c529139d1f564b689670ee625c23e8c52912d91f06183836e8e8b1d1401347a78ad615a44f4477d8d8a1b0c69f475b8eb6129a3bcc2f905de2fd23b8cc8b01c22fd226bc69b09ad1a4eabe86931c26453a364c4b50966329a2b2cc2f2aba327a272cc0d0ee63062245c41109c90cbe378859b097e4cb428586a30aca18b436480ff031e122c1974757a092322a086cf831fe604347de4753887a5c923a2c35127d11cee92d948724391cd60c190068e0f1ff4381c7b12e251a460c086908df714a464146e58cca481a0fec30d03f91b563328d2284b30ee49f1835083d7166c20881eb03d2061c12c46c18d361a74564469182ee009a32bc53f0485186e5b682f51795175e041945d092f020c2eb861b0af2537c33187111afa1c1c4f685b90b6e155491784972de24c9c9758f0a8c37020c0b685d68c1f14ac34f86ea88af104422b45d799aa175c3a28c988c0b14a45e145d78106198c64c89ed07e646f437d92070bae17969e588a50c0a0fcc331920700920a640dd8733082250c40fe8d1b0d22088c32d80b28baf02c453f9043160d16f62968aee885b05bc3ab800c863f0c7c375408399ae27b4041842d0bae4b3c1cd85bc8bc70e6c96745d78faa2f3a2e1c40d2a8510b6041842d0b8610242eb45c3810610b44f687172976170a216c9ed237a326417c842d13da29fc5b787350e761da449491cb04161792216c0830b321f0420881e911ce03ec1398c9913da0be48de8a7f0cce1ccca92962f0a6a1d4a087c30506ee527a041ccd513da043c21680830daa0f9caac85bd979e0bd45b740838106) (ReplayFast.packedGroup 6 0x29c49478a088eb7072c76940e181c21d6a2a7c4030a9d1986330884290c3146c55c44e587fe1392372c3f30dc920e600385d68f870a644144777881a23523a8c3d310d11cde1ff8c4e8cdb185c39b462b80721dda17ec3eb05f9140e2b685a4869b0ff41ff8ac0866715ac1ea84e2862715b41e984e2831b163457d400d8ea2003206ad6e92dd62fd2035c221009a01240764029a1ba06349854007800e140ca7880070a06102414c802907ca351c2108667018639a415f95b70cfe03541c8821f0f864bac9e8806b20ca262210fc299069903566a3842105321024adb867f01aa030c34883e50cce0afc734954906664b1c97582d927a218ac10f879d0b9a0a8c18943338cfe108406a80c30d220f9414c8667057e39a442695490e2610243e1866d043e1e74430923b0b9a0a8c1e59211265e0ccc41c4861acbe52ba281c029000e351c2818d572e3226bc4b9875b10965a0a3adc9af12e603ac4f2473ba3961cea281c00710c22d0c014800710c21d6c1f294a30a0627ac4de895b021e27223adc029000e351c3ad4861800e00a46a387130eb75bdc3d3967b0eb51e266ad91a68eeb446412790f68eb7169c4d787f1238e279494789728e7753e43ba405980b237da349ccdf135d16ee361963c89a326f4af4895a8053001c26894f10051157e2be843d09cd0c6e18d901289a3001c01482990812351c21095b7000e00a421080c301aa1a441f282990cce0afc73480b10e2613448de95491a8e102416c867f258e4bac9e880770c56087c3ce85cd05460c4c1c8906510ea5c0c10b85a90d261fcc4308b5c86270a6490883130b76157c1e5462b87360a4a2ddc73b0a2d1346204829907ca16ec3e1862b09a2108433380c3057e1d6c1a6c23d069a0d7c1e5475b8c5630cc785466d853219b411982232a4e1d122a3c23f10c50d36187823f0a8d0beea2d851685a307ec0d942cd88062022151c5492675096e1df813706a1096631087888053001c1f28029020a591c008859b0816199c74582590585095e2e6921a8053001c0148f0b07ca4fac73f8257096612d410b82ef17ed095e94a8fc920c60b345978257049e096c83a9051214e0e5caff4217896612d45ac41218ada04844fa420d9fc6044c7aa41778416199c8df402982ee001c3ad83e50836102c082824d054621ac3648407082a41d47e490270052418c923925725ea085c855800105a20d345f04029859a0d2417d802882ef001c3ad83e508360ee4205810510d6083403681770e8921ae003875b07ca106c2058867820a3c2a106c20d271d218e362836a90c3472c3af874129d9217e92d94b306d5062622687e480830624020485d8cfe0a4a42dc49521091d6e1cd80068c9f15b4254c56914f1085e25984a881c3038406e821681c32bec0708ac089a31bcc1148e68894f129c3ad8f5904c24422035c07500d60a4a246c29927a20274021938e88ab359485b84d1210d0e8634380470cf1085e06f8c06831b0f6c1ec8a60821b11fc2398f5c820757b4190400782060634003810382062752003d1bd000e123408187791926298c22a8c9e800f043414c80070b3e085c33394271002216c8df80c30e32160c9e5864f0d4a0cdc111865b0166508c3488027035209048fd82de821b040c4ea859f0e3219940818779021a166c08183a1000d216608287448ef312cc64543a190b21de45ab423babaa03ac4e641eb8afe2d12086c1051f9207ac0868ade83d7037c0708ab48207001c8de8103074207ac7058e0d05aa1cccb7b884b0475216e1f591ee83d70e84081800707d646f42cf86510e325b5c452821503d65bdc2c1864f05fa59ec11d48198a96390a1d0c85d091a206428c91bd02065c6400383eb07425bdc42d85a7060e1fc43f991c70ebe217c8db81390a62060c1c6967d06d60ce421d81a88743206428c91bd02060e8242ec8190a3246f40819719000e0fac2cf871927961aaca11885d2dee216c08285a7060e060c1c687f10fe6471c3af885f2da646dc058813903520ce4993843b042a368c1b58745090e1df242fc95512964a3c4a2485d8a320e8242cd30310020ee47454819820621640039423237a040cb8c859f0e325b5c40c96f7020a59ec2d387f30ebe216c0c1838d1a2641dc0d8813902aa0e148db87450126251a42dd6f704775c6411d4819adae20621d0d5a32e1e0e8211dc23b0b4d216685d884b8a5a277a40cd5a32e1e59ec1d0d71912b627944e483d30b1a0e8211dc7fd0f6208ea29fc3eb1ca108ee4ad8fcb1391040e081818d8b3e001cb6b87190d9242c208ed73514e1040e00383eb047615b408e8103031a0a643339427057e02c410596d30ebe1fcc82482f9152513961fd8ada831b040c11d856d023a0f4c00383eb031a0bc455d95e705f22acc54483070716082c6cd83390d3204e48db87610ebe1f643f98dc5066314fc41b418d847615b43d787db20922062081c0070e6608ec1e9856d109641243fe87b105e21fcc3af96d30162001c1f58667260613949e582f905860b041dc829b042a0cc4af3818d02065a6459144e58ada412417887f323961392425c0070e6620661788c06847746f411d881914f215a4b9a8a089033001c8de8733103121161bd8a5290470dec52a481985e228ea40bc56914d9200e2c182ba8ff714a453647e98a52255a3b7c4b31881)) (q (ReplayFast.packedGroup 6 0x1ef420a8007092e55a4b8c86652d561fcc3af82ed12b6262498696d2927b105449dc523092d24de2598a70926b14b42948cac8d5b0fbc35694948e77501439d492f85d2265239dc2f113e60f54b8c83fd0f7a20e41f5858b05da1cea3dec4152d891cee1e096ab0a461fcc19991cb06e20dec436873b0f7a1a64a718956925b13e4851492b950a022453847cb950a2f54acf89f28b4b1cec3f944ad8b4a1f2c256487387aa21ca2d2c4b30b4900ae320802a9253033c3338cf905790c8e190832303fe04e414a81b30c6a146437542d18a620b423d0c40529fd1ba666e87a10dd118662be8618924f04cc48a82c4924b14c4689473d812a068439e49238d76127a192d4d90d4204fc192455d82ea58b2220c441004d09862b7855c84a7094c79e90fb04c2436248ec10d123909b61d78fdc84ab0ebc09b425384a609541368f4c84a744741298f8e821b248c08688c2924711b423c847b1ec124867bc96a108ce3daa48ed70d1eed0146622914c80070fcc33793cb057a536c1df83b9284a014448e8d010f3a000ca34491d87e6536c14d80cf0cde481c097812b0122042215cc0b706c9000e1f986ad2b6a0cec324800305711cc61dc83bf07260d92387c1c90272239212dc2c1058608541dc829b04e607a40f2855301ea238412d450b8d9649f4298862d0a151a8e2bf86a32401183e2bf870e8387070c28ed45d193908e61c982392791134e398860e8387134c0e180cf0cde0af4a12851d2af21e72485d59b2846160246bc2730a9615240f481e7076e03d42c08277026d14760e1879f182e4c0c1768b7289a7134c1e981c307e6033c33792071616305c66188d707020e14628930316e5134eab38a8283872f4c0e183ef28ba327426988fd0dde3bf447d44d383860fbc33195b5199e55a4541857128ba32742c194950d4a1aac585966709a631cc1bd8fcb2dfe1eac05891c7093a341c24382e903ba200c60b80db04465b3416f44d383860fbc33195b5199e55a4541945d193a525434c8307071a134c66a942303061474162953311f51476a2e8c9d0cc6160c24e848705d2200c2a38c1689a7599c585851f0976134c1c28b730a3a23ea269c5712dfe26a405887ad09361f5c26949058e262d0a47ec3072b3a05ec1d3838d01e2238447b488587de224444248f7835219a604d939283872f4c62881c30e260fa4a6394bb182e0b9c5b941c3993a070c47e866912091a5e29884bf11ed19a6331809b2cd255e407880f5019207ec48382730d2e06ac0d483af076e4a74a4a84dd0545070e64e88fd2a6e24744858a832c3224141eb809b1d5231cc585854f19aa26a429884bf0f56341c33491c703ba036c43f81290162070c09c93990d4603fc11182a09217242c60b49078afe241a48fc0f32b4d247648588fd0afe327460b8663120a026c1c98231259656cc14587530c7a003c110491b875e343248ac30d028e541247ed45d18a223f4ab38a8318e6043c66748fd98a2242cab388fd193924462958c7c91fb2a0c6678c1707021a7c46a88fd2bba33545b9830303060e4c698490f8a6e23fa485c2e91939241e3318752920b0bcc5b9490385e60ba459649018936353c4474753858a1d4a47fc09b23b523f634f813f2bd248acaa8449f9a9e551424f47dd962e1f7447746ef8d961bbc63948fb85d2305a3a9c49b093a10fc24480268d5308fc9a946698d521d4a216c13b085916562c98595197507d61c081f48b0f19a4401406b87ea161ca9e806a90030e34400820b0a7e0b8e171829b11c113fe27f92872c1923de300959a91af2c9c46b451d871a0c1c20682310eee34c465986330d7a059428e8cd491eb07ec0d548f181e2026c47081a8884b026c1c98424912f0e34473479f8532225a0b1c0bb02c61a4404781b0844b1afc1be816b09fe1e7c11248ef87b25882476d4bf2a062c5a44bcbb11e82104407c817302f2225c0b194b491d70dccb1d48e9811e009a473c3072b29239629b81ac910304fc44048e1828a055401348df86d6306c14848818d3e220246dc08f035d153e1bd854e91af56fc20b83fd157d235625d851f0bc107d61c28b38801b00340a041f383e607d43d244d78976135a2aec4bb0ab9234610a80268b231644ab948cd870654e2465c7172c5515d62ba84e8918b0f8447848c19182113a387c3f30e1e56d4aec48c3a2ba462c23a8f7880b70fcc02d466ba4c60d0cb40405b8cd6016a460c81b0c5107f614c840d03f922feb4b86d119c518a6314925b05bd147628e9446917b04c439c48bb86e2158245cc6bf1a5122d62b59654893312cc24c464388061afc66d425187c636920c5c29f004d061662b844718a9052e1d3818501e20944321814b075e0314163818b2a0922ce1c5951e91630c1c458426584ca43da458d1cb0ebe3ae2456c29f10f9229e5cf82e917cd228e55882e9158122761df83b106791ef68e583d510da1bfc27186990c920dc43de96f51419226635f8b4a912f03e4a798bb0912b081462f4893876e34e235cc58b0d7122362b484e291173bbc2d54889944a3f2c5cb421184220a52442c1cb0681220e2c68c8a90ff19dca7a487d881a4b7243cc24105bd21de07980f7004d087e00e821e90e70f445ea48718afe4802437d64f0fe521ae29685a28a071f3428145a58b1a1692434c58d0e8d218e0c685a89087) (q (ReplayFast.packedGroup 6 0x31da19ec1eb0ff50ac60f586fa81d315ac2b48cb681cb15f4462400587a615b41ff858f0a5220dc002958509c643543f980e901ca0dec3af842d038d0aa629692ac84cf0ab48c6421582c62f6a09dc3eb0b4a1e8a002c56d07fe163c3f887f3238e1d7c8da81dd236e5b4c09e813b000907368e083b7072e0f8c2cf81cd105e026c29b96e082c70ac41cb83e30b8a15ac2558ac10b1e099c15481590ba64fac8e083b707f20ce419e899d042a1a64a11853102c606b4a0681650c921be40ed45d3872e05641f1946f238226741db8531060719a48eb42a98b1e0c0c69282a88607163ca3791c1133a0edc0e682a994760f841e08c0c839b0e5c1f18151039a23dc05c80c50d21099e1588a13095617141588ac1072e0f8c3878d5705522874133852d16f5099e1f081590b1e15ac2d387f10fe6471c8e58d390dfa0c1c34c82670ba50aa6560870f072e0f8c37b88b705521464291852d010612fc4d1815906aa3f62154c3df0b1e06dc2b586ed0b4e56443f9875f239634e40e386ff06060c1c154899f08060eaa45bcd571582163c2b5894b116e28cc2d348b79aae0f8c2b587f10fe6471c8e597090d32538c51794eb14691c3e2c7870f16fe262c29483c1073e376c5be470f8b1e0f7c1e089a7280a1c3c51b476f8a46020a01bc4bf284605641f594db057a199c2be924d27320a6c10a820b0ea600dc34888da856312ac56082b10ede14b45ff476f8b8a0f542c783ff0746471c8da81dd078215ac0db86ed0b4e0ccc3f9837106f61d7c8e58509117a21b434c8a3b07da0544a8f898117c50ac6158876d8a5a2fa2158c8b709561714560858f0dee15ac2d387f10fe6471c3af91cb0eda28c41f081c723b2532c34c8bed0ede0ac41f594e317ba100c86a88bd2ba90ac6a36864901622de41588be917d612bc4a090508edf1dbc1f594e312c11db64c081510dee479c3b648bd80be22f40e242d381420b4a4b0c8391c96001c5178961086a2f722e2c5c5120a3062511d3eb1339174e2c789612b222e047258b768b8b174c60c85c503d6288a2e9c4ab1582174c60c400d806600322e9c5d32ad21ab452045d397ea0ffc2c785a70ffa1ec4ab48a450ba619945f388011471174e2c785a70fe61d7cac280db07fe174c51d8a392da6026c524c0b1025128e651d8a39165d29167e58a3a948315b42b48a36885b0714019842c8b8b148c2e24a39870a0c4a514c16b0c85288e2948c0c8c630e340c186c506d618c4289488d87a22232509c00728de26722e9c58f0ba526861f794950cc6033470d476d956a163c3b6476f93422de45f98e3b14611db65f68bf32cea0f0215ac4f900010ace15a82b309351cee1c8817b27d6581421283af016d12ae39d84ab17b64efc5fa470fab1e30022e9ca3b135e56445c245c78ba6578a255c76d0b8e25343b68a132c2a171c2cf87911726314c52583dd0ad612ac3b745af8b5e4faa255c79114965854629840b2cd255e490580f101920ebc255870f2762311a387cd4708160e6cb34957901e202c406484ab04e61c3a141c929057a0a0ca86476f85ce2cf23b6c76d000e171c39d8c2f08160f942eb841b27d6344400086bf18451db63b685c713791db6509945d0b8e1dbc5098d470106162c3b685c7149656345c948699d425a723b6ca130b8e1db41cd88691679284e2e3873b185d235e524959117210c763b7831c90d30b9c177898c9007298452c8a2110d2296a109c2132d611f1ea0f89088b8f1cec40193bf11e2171c64c86cb1916220c46b8a630f8e28462578c8093d3524434147c798be1afc291856d0b3e168c3f887c713d2324a3e3c7df0a4612ecb3b84471901171e4859599076e0eb42e38b5705ce1f1c5d64a038a4631ea4f4c6ad0e3246824ecca59095e295a401c73b277e200a4ebc6bf139126d62c585232b222552401c9d52dd626d441c856d2d561fcc3f883eb0376322c3b889d718be103c183838d02f638aca1d92211a7218bc64f86651005275e3ef92430a461afc6408447110e1504b3b49cd972a14a4ac849b5a77e501453149b38d362852225c6bf18cd074e2c28fff0896074a435c58d095e21aa412d1cb0ebe0f843a093fd0dfe02c409c8649104926c6a2e89d4916312d4ac6473b8e7622c45ed493f86f624fa4d2c52d06251cee458873b129a0ba45c9494d819e55e449448fd819e199c4a648b18e7623f40778a3b11e25c3c4ce817d1162242c28c809502aa301c0d4858d06e20c4a4cec6cb00022f9c35f8c12826b0c240a68135273123f647e873a92cb148c2948a7292ab2f3c35f8b9e91e3103c183959d071a05ec79a83a711e123f612d895507de23f44b286cb000225e435f82e9173d25e61748bce92cb242c04a80c9025d255612d84150b3e1c6485882e9178212bc5db494dada20af214ec6672e72536c344829d2699250e2c68a708f8f0fac4859599018e08543e3425b819e0fac333825a91af4784aa680c50172235a458c90b02aa22c24a0d5792a5922c6485817d012a06aa39dc73b17b61cec45889ae916b39b445a48b18e7622c4b7388392ad2199451d85230ada339c3f9875f2da60be40589303165d22c639d96e71072162c4588a3b18320f541e08e3f181922c629183eb19ce1fcc3fe87b105f23f2c60c8b2f17ce082c458493f8d7e233a39dc73b05e226f239dc2f10e76) (ReplayFast.packedGroup 6 0x238425093d71c661a94111840d06be177c11f8ee8837f06fc456426f91ce0c1c20685190f82167c38c8f33210209bc0ac853109be06a4b7e955321260594851845f2db6169c3f891c7141a097413a906f218208fca9d863e84df167c38c8f3311ce14643e096730b3e1c64840895d04de163c2d387f32396286c5ba94cb16d528be54e8b4b131253ac5b14013a612419403c819326ca004ca1444df89ba137a506ca91236a2d3209dc13b13a51f063e08a0d143b2ec40bc81731e8203e420880950136062a506c7c1024b2ec40bc817301f20b1409249cda1021b5c86649a18c6e1b9a1bdca0d06f6283a3e0c7c108222684ab483ed03a2566424b859f0e32395cacc859f0a6d268620889a1060e05ec7a4838d1d064bec11f959923aa56742a980fb11c206a409b86df00864d4c19f49b5a61241946a9923b104d26863e084112b3225fe3ad84969257273452648c58ad2218425d93ba917f2c545898fcb141522262948ba490f324d42d587f30ebe2c844c4959f14351f0620891c08eb71b2c00086bf14aa26d44e446fb8d9a3efa368c9c7173a0bd45a446ab847e1f0232acaa30df62b82322c2f712e50536111814c8b1b31ac3a38b9e878f2c0ca4e8ab0871716345534235949a0e2c5ca40af853e03cc24480bd015d05861628027087e058404b96b8846718bc289421185260a54119835f04220a4c01386cf0caa08d496883c7098e1d6a2f4c2c50935161e2e485cb0b0d17562f4866c898722244b842418f8e41920a6d4c305be09041e341358afa130c0a6813509da137e6a984df067d13bea0787f2899b5a5c45f86d10baa13321a0c46522f5084604b8210860301e42774213843a0d020afc87f07da084c16d82e10cea0c04357815e84cb09947c5418b831652ba321d03d09f245ba2e9c67710f1084e1df8213078d0aee1f78663292a160c35586a504460a84341863b0575129e3bc89ca811b129ca0f808c87170f742b681c486070e2cb0842178b3e085c18145a18e825c1c4cc43038c8a25fa13bc3ef0cc6525435586a504460a8416f86830c4a072a11dc4bf2b590736725816b238e1fc4a6a96ab0a76168432140bb85d22f22001c30300060f8c25581cd107251741cb823b0ba65bf420d8cd7076e0fe45838a7f1a721da43f981db03ba169c0b280db0a3206c409581ad011e02ec13b41cd8606000c1f184ab072e241404191c119ae5bf41db83f9160e073453f8d390ed2076c0ee816501b623dc0a289d8839b355c0e646f997aa2684516430380060854462892b23820edc1cb80c5120a508c20283e30df20c0cb3989d901b624d4aea49d9825a04ac04782c492570854462800309561014a02945d125615b407095d51012273e364884a9257163c4ad9143238e1fc449549a1853a2f224abc9591342255a062d42302a2553405c80c5058e1a4404781a893431d1c4a4496d94f21d1c51648c5800612ac46243038a62056418146478c8e02ca4afc09511d123161cb83e3280a24144b0841b076e2c340c688c50bdf169c2d485ef095e2bca462c7f31a72282200ac015036122264af896d2dee1d1a3e6c971155e281cac78af8875314b452b42b387c2163caea90d50b4e1f3445e429d87c20f0211dcd25107104ee4c88747139d00de18983710275000e11d8037042a12ac14e8003280a10142c782b307aa22241d4928f0a5a328a444c5d3080a163caea833305d203ac1b88bbb027629ba159c5d3080a32f40758caf2ba9000e24b86ad1342000c3278a1d13b10a7664c823b847600dc10a859f05661c6414e94051112231448cc1590a624be2462ca1d145d0a761f5829d1071222633488c50a32222425f857d02b213a434c891905d214b45d7491981d64a3cb448769095e472c9af82e91769222633490dd080a163c51981dd251e46d43fd88890f5a14a43af8919117a32da519d0dd080a163c8e382e9074614a45e34a318a522652462ca2f097e15f4298858f2b0a169c07587f305d228944628bbe945f163cb3995850b4e0ba407587f3177e3a745dc46698ad615b41748a2a85670fbc33185830d5a47843278669143a20e4a6d80cf058251a4159488985d2222250ec2e9142714a45e446698cd227661749585134f03ac5e049a38a5232e2216c2f113d508ee01b82150956167c4d18719134e12fc2be8531047635c442a842d13b108ee2028105047621244c580dd0ef25cda11dc23b1fee15ac0758c8893b32154202899e934f50143348c930b1e200cb3583c1193d268e20286ad192615a4294899fabaa03ac645442d931610b420280eb251e20243b488c513b1262e2968c7e91e72154202858f2baa169c86a80eb0fe6296464488f30ebe59ac45e494b9912320c3a38ba284771014b7c823a8df30ee41d694db107100de10a84ab006d19a647e8838806f2c1c334857d097e2ba437c85311302252c01b88389297252c4b0c56b0ada281a4a5c2e913ee2abc5538aa5118a1fcc4354669a80a1be43348ae891b714a455446698b8a0ff446d86670cd1236e1748ab0916f04aca70812e905f169c3d1c7f30e1f1d7c8e58e6d0dfd1bee1ef957f07811be657486632b6a55a431c956907fa198cada8669831a282458183d30a52138c1c2837b11462a744008ada8c7315b42b48a008ba715ac31c45c58ad615a458045a581360594ad8442d8a5a)))) (q (q (ReplayFast.packedGroup 6 0x55240ae433d8ad615b4515415d8a322154291808325f20572119c0e901161f044b08aa313ee2abc1cb808d0fe6412455340e9aa9201fc0458c7880ff022c3e0807f046655244c080e8846701fc04587c104660cf4aa497190b1e169c3f991cb09920c544a889d310a647641598699080620941c689be867b5c644b8894512ce0e5c04687f32dee169a119c07f2e32022c3e080e907c60e5c19e858f0b4e1fcc4f9858f12ae5c643af85a10162472c9fe946d02721924119849a867b1f0403f84c281d304ec2c7896680ff03a44c080e90116004c3e0954900fd0cde3e08ab0811b472c04682758d32209203fc15900fe215413a858f067a169c3f987f723961f2419b83df2b225c2437f8a0f0d321924ae98a572b5218dc25a8482866f163c2d387f32396132418a889f14420acc8ec84030d323ce41c6882484eb2a8c4fd957f2b2103a60458013024209d419b9549083e31745aa837d01d1107e090858f0ad6169c3f991cb0fe2471c0098275066e022c10bc21712950cde0a883ed060e0e349c94275811604842c78275067a10241cb83e30b3e0cdc20f44a183264e4a19eca612b222eaa13ac1210b1e59cc2d387f32396022c0098275067a56444b6433d867a0e5c1f1858f2ce6169c3f984a11a724e4c50581a323d912861df83452ce6100caea80db08124e1219ec39707c6163cb3985a70fe6472c15895912e121a64180830713b60cee19d801d03250c0634d8a4e8563163c37c427584ea5644b84869b14b509d65d294cb144104863e0954912b902368ec970913ed022ea0284150026167c0468519024224f4b3d8159097e08ec2be855f2d5202740c0807100de06b475d871913123efc04541558d323c0a046c1212e3202342c781550b4e1fcc3af91cb070a261c4a388b512e90486046843505f20bdc505408d882a0482009c013072e023418081eb067a12843f1827500260e5c1c6808d060207ac19e84a10482100cab4880f04a20ac2250c013072e0cf44ea8013072e0c04ab4833d04ea163cb638a62867b09d42c7808d060207acab48013071a0e5c1b883ff0652146419e8a3107a2105c39b87ad02ca1d7c0d58139236e1fa219ec275011a0c040f59569086a12a40098371072e0e3404683012ad209d419484352e6a0cf2194c3ff0b1e0c4c194894908630bcc4a343298b1e0ffc18981eb1bb6205c2d384e30ffa0f443d882f9117d0c06a0283010a32004c1c6839706e209d42c7832902b206ac0b2841d109205640d5816510aa0574224877908611126526958f18ad05765ca815d1745107686e8736865309d42c7830100260e341cb83712ce60ca41208403027609444a54329ace6163c28c90dd2d761cdc3d681650ebe06ac09c91b712ae5cd43fd4301a80a0c020aac58f0b4e1ff43d881550ac25b92180c08d00260e5c2cf844904ea163c009838d072e0dc4b3985a70fe61ff48e587b12d7603a4b36427580260e5c090c7c112b9023600983970f82125c09085232ad20e5c24b858b071a0dc413a808d06020e7c79c43018602392c3b587e11a1502362c5808d2dbe25f213ac39712b909be2c5826f12ba09d440785a70fe2471c7258c59125626fa13ac329060104860098397071a0dc43e0876f092e162c090898112ba09d442a85a70fe2471c7258f3884eb162c86e83ff0e6e0ccc189816b14a509be2c5827504dd0e7e201816b145214ec86a432987fe162c0b590d50e6e15a41e882f913290c0617c82f3131d09d60468b3f10ca2d3a046c58b0e5a0ffc86a84e302d60232137ca8f152a2a1c54683fb1119094625980df101109062948c5881d303a42c785a70fe21fcc8e391cb02aa252c09d82179bb653ac1cf8c59299a31720aac58f07fe138c17c9678828b05ac39b41218106148c4ae812101d332443d38f0501d104862c5895d0b4e1fc43f991c72396392c0908c5918ba3bcc5ca412187fe0ccc368408d87a22c4a009c7c10b3e085c0d881b3028a0554090808d066e1bc41f781930026060412093650b9218947639308811b048410b81b302aa06c485d8f332102023412882750601048610b81b30f82107437883ef032656f40d981510242475c4bf826f04d20ca44c484b30ff610d4158426fae0609bc2d3441d8f82085c0d9815123ae167c19b90bb0652262425989a284a310340c1825112750cdeac4871886535c0c29489891642563450a426f8fe2471c517412182425c62134c52915290976389841c8467354c301833e843b48ec119936483270c1c74181bf11c1004e0c9801300f21f1a039c0732a39085e28c87c12b1209bc12e92bd04d206640b287c10a325624137825d2ad225fc2988181042e1f04ac4825d2ad20874a9d867f0c7e189448482df2cc2507a10ed30920ca26d49b285c9043a0124b308fa92e32272c4b484e521a909a63e085192b1209bc12e92bd035205540ac87c10a325624137825d2ad225fc10b83ef04d219fca0f89090c4a224417dd6c90c7d09a69849065066e3b1c194923b1d9a17342a5854905f5085e10b887884bb167c38c8f3321022b4c13481a902ca128412e827520de0c0618090c0894321d486a8403169509a62c7813902b205540a896730b4e1fcc3fe875f23961ec4250827504d24304a0f905c8943163cb3688bf236e0bdc4ab426f8b3e562432887c1060e3a0c13783ef037e) (q (ReplayFast.packedGroup 6 0x7561ff84150732163c0ac859f236a07540ee816501b606b40d4887f0a62024c92580830e321b2c15a90a28063048442780310b1e16a44e785a6806300c400981210b1e1fc43f991c70ebe472c11d80831c96075413785231e7109be090826f04ed07561cc81d484ef048400283e30f965c2434c94e314aa567c4e4423b8fe61d7c0188121047609be2b587ca84b3100c62f423b800a12fc29887f323961d7c09081590f960d54b84403182420cf42c7803102cf169c2968bb68063004c1cc81210b1e1fc48e38167010600c40eac307081a08c49658e8306ca59740138165053e58240ec41678242004c18a800501162f542648b9f0fe61d7c3f891c70b1e100c0ed81dd115e28b402f81670e7105760e68b9c829b0e64298814c82b70fb41cc815b003a4f5a090c6ad000900c67258b9e800b001407787c1024200c42e281d5000a05441f680130732057456d83fb04de08ec12c96c31e6e175a137c7c1000a04840ea8031002609dc1f68151073205741fd826f047509de1cc8519029909be12c85c50b4e0bdcb7b4259882a1fcc8e582f70fa908ee5578aa915425a2a0adc39907da0c1c96581bf1d06056c01341d582421f0401895490caa2b9a090c00501de00c4009936f0242167c49d87190a6e42ea090c1d5024224d42b489eb07fe085e6ed8cb8824324d4009812103aa163c2d382f701160f4421489c883ab163c009936f03aa04ec0458005244a4dbc49a858f0b4e1fc43f991c72396085a0eac01304de4dbc62f936f18f2100c9b78c8b1bb62752090c0310242004c9b78bac8397266cb9a8bc0829b508c0a883ed204216140ea80c101a61a440a6415d860e59f43bb414d812606ba090c58f17922f5443983c0806355a4002c7c1029a2ac40a68031000a08ea019c5230c0900160a680310a460b240198435179222bc0024033829a0574018c14d145a053409083ef03960f4c2c7856d0b4e1ff43d895bf06e21fcc3af91b72da600ccac280a10fe2471c8da81310272059402f803104b213c41538b9e84b305bc3aa88af0e39072e0a695491759053614e82d30f820a7431c81210602053428c87c106025b0ca1182f70fa20fbc33185870b06525413b86a501ee088c16282a10d0612740e5862304b109be1f7838d0de2064c5fc86a5060e38cc9eb8e83081a060c2a3835f0bbd05363e083ef0de2198c2c394950d4a088c15081cb04de5bf42d3814d0fe60c1c1c68e83032606fc9eb823f0ebe0de4b8392730162126a137c3ef292a161c35282230542072c0c6826f029b0534272831305762b4a180c14d15d10b4e3e08a0885631f04aa48ae8853b0a74197829d14f20a7416981210ad20ac2169c121029a298a14ec29d024224d42b682b1ab0a036c13b42a7860e10345fc90070d520d9214ec121053a0534649429d8242053463c856d029a163c1f785a70fe61d7cb8396ed04ee02c409c86630b0e160ca4a80db09360aec24e86990d4a57542198d53090e088c20188c5110a317c64c826f8d8a1cd2134d0d5080631aa045c40d011504863e0812104d22aa43e08aaf07161f0414e89f684d30484158424187fe0f84376858f036e169cac290d50fe6017c3af850905a6071a0aed5491111048609089350f8205741208b031d3a1fcc0c687b6848355240ae81210f8219520aec1210f822c32090c9352ce604840ae954907be163c12083c114b509062c785a70fe6472c1ef86ff2e121bb43f891c7036e0ffcac28333236a0bcc15380db02ca26cc3d28303068e0c020aec58f0b4e1ff43d887f1238e552453083d12b0a46d417980db02ca286418195e714a5048649a81212ce60f742c7882e824359cc49a80e90b1e169c1ee87f1238e56148da82f301b605942148c7506062dd2074d549193d022e118863280ff163c2d387f3036e1bb41f083c10a120aca009c01300fe1bc41f7808b01d207ac2bf85d723c21d6a074c12100fe55a4b3d807f01d205361f7814c81d30484b8c801300fe1bc41f7808b0f820b240ae80e909e20904134843112a109a6278858f0b4e1ff43d882c904d23f2c4ea4269937e270c4288004848326444a48995108e0012074d7190b1e169c3f891c713da03a472589bf05e625ea0aec1210f8225ca090c07f2ad201fc1f7814d02420574009807f0de20fbc04585290482100c134880f04a2320a134c12102ba0bdc1344241848210d45274269911210d411dc529144d057609087c111b60bd4134412180fe55a4090839700fe0fbc12e412182ba163c13795910242004c03f86f107de022c11d83291e72100c6ed8a5884df0574516858f086a5b1a0aec07f07de1f040a68ab105ee2ba2090c01300fe1bc41f7808b0f8204842c7815d2b22053424b826f04770dec1c2837d1e710576090801300fe1bc41f7808b0f8203a40a6c39704b903a624b826f01d2339c4308a2681d3163c3f887fd238e1ec472588bf070a3ce2045c307071a128203fc01301d20564045807f02ba107c0418849072e146478186a70d5e146411d809d23f6053220fc52300fd0576074898102b908ce29185d682bb03a403f808b02ba08ccaa481590a321dbc97c88550b1e1124201825114b2563429684a684670574074815900fe146404587c104660e5c781869912c21f34b848fd9107a1e344ff423393f6563c56f415d81d2056403f808b0466) (ReplayFast.packedGroup 6 0x13c40b1813b0ede004a09dcc9105e21e9a009c315000a058c001808b00260e3418381210066162cb7c89570276367c174869911362662045c315000a000c2918315024204a40028163080a00cc001858b09e2167c2d390d50fe605940b587d7011604e40a8946f14a6135c5274129a44a59ca009c0130ad207344e182f118b1004e20290d52df2004c0b582e9137d048600280332ad212a418a800302c613c44b2858b0956169c3f891c71085039620290d52df205ac4a74033862a001400184f1095600ccb618ce70fe6472c07283c71619039618a8005095600cc06bc163011a0ba44828ae8811b0c5400284ab156100ce18a80050006148c18a80330ada00140018ce70fe61d7cb7681390b3e13c40b1840521aa059404582e9133d022e1cb88e480670c54002800309e200cc0b184050ada269caea407f862a00140018163080a15b486a816b2baa03ac5cb40318a4601fa009c40509e200ccb7c90d502d6263a002c013000a1f044c08a09000a035c072891902ce0e3401881210ada260404580130f820554b7e808d0fe65aac094415585e62a6a072c0310242022c00987c101ca0f4c2b6815515b22b543d196aa82ab15b47e587af0fb65aacb7e81298b7a169a072c005097e14c4090808b0ada004c3e08adb1f961eb40728b0c81af022c00987c10c8a00c2045c013056100c619b8013800a004c018808b01ae04a40b38981029b0bcc50d4129800a2604018808b01ae04840948a852a9205342968a6a829b0ffc2c7833305e60dea094c0050026260404581210062035c094813507a20ffc2c783a3238e46d40b280e90a32208c199413594a6073453e412987a20ffc4c0858f0a6203a40b291b50e6e471c1d1884481af022c00289811459022e01883ff062a00140098981036e13242b683d3026a022c124816701ae004c0458167000a092409a803105e62dd2045c135011600c41e9856d07fe004c18a8005130206dc264815d024204a406bc6ed01ae09bc0f981550a320aca094c14d02521eac489830882bb0f4c2b683ff036e132418a821102ba1bb406b81f3238e0acc8da85190b49057604d856d02ba14640748165236a471c3f896ab195d05762b6858f0b4e56143f980db0ebe2924b694135811600c40028013130204d4124838d02ce08ea09ac08b00620f4c2b683ff062a001400989810216163c264815d024208ec09a837104825aec20e85190f5605540ea415d811600c41e9856d07fe004c085858f000a132418a809b04221efc09a824103b64f9a09ac15d1799022e01883d300260c540028981099214c4a1181eb1232022c09a829d025315b41ff858f029a1eac3d691c70ebe0774b6980db016204a404a808f015e009a0a6c2f31f962d2209ad4230a6215b404d80e902ca06048da87690ebe5b4c058812901e60582045c315000a07ac298803107a615b41ff80131302163c264808b236a0594074813502aa09da09ac00503d62f52074c09b2b61022e1e991c70f56022a018c00500262604aa4803101d20c1c124838d1d06246442a814d1442298452e83df2d561fcc8e586fd0dfe1a64324857d026a1d4a0a6c00513025524074824910aa00c448c858f029a057c00282492a9259ac4c08855071a1fcc8e582750df90536aa48249193d03a600289812a92298caa4858f000a15b407486ad0542057c0a683dd0ada1e8a074c56d062a55242c7800502b2132429884bf03d659ac074825903b60d5437e41db906a20f48e3872f046503a60f580e8835f1d7c0ea4031800a004c4c0954902b20e6404d8167006229340a084030a6207ac0d7885502ca0ea486a4031800a004caa489810732059c018858f0ada076c10882a102be0f743f9875f2396071c37e86ff01621a64324894126390a8664b81cd18b908460b3809b07321bc41f787f92b6a34d433e86810cba1b2c1db891f0421076e2b68005002655241cc809b02ce163c0ac8531097e07ac0d78165054209640ed80e50ed10a862b68c5d0806262c86a4031862a2e54510814d080615b40f58bab006201fa14ec15504dd08ee19e90dd07fe163c18a815909920a742d385191e061a6415086fd02aa08ec41a42a1ad562f3214ec33d21ba1fc43f987fd238e1d7c3d891b504ee5aec1c28b1e84ef0ffc2c781d50745050652681cd14b9017e0ee81db00be04c40a0874d0e36238c0b588f884df15ac1ff858f01ae08ee0ea890c82ab05643af87650f5a20fcb5d886d06e20552119c1db03ab471c37681b703ba07cc45e416787320c1c11892cb1d06597401380f3053e20a20afca030b4d05365ca81cd174d022e1d18a2b1f962e72018c52d1741004e090800502b2004c018815b0116175c0a696ab0ad65354291839f138e12d4630414d829a0ffc018808b0bae00140ac801302b60e64090858f0fe21fcc8e391cb1c96077406d86cb0616057c1db8d9f0d3221b45ce82f7138d0536018808b0bae00140ac801302b6355c090814d02ce14ec2b58c5d046628a20b3d6ab0bad0536018808b0bae00140ac801302b6355c3f891c71c96317a045c00500620534009403180260484002803103aa471c045808302ce0cf417b971882cf1fc4b55408b80620484002801303aa471c3d596bb0116059c2b5856d1089059e0098005024200c40ea91c70fe2163c2d3816705ee212a0b3c58f02cd))) (q (ReplayFast.packedGroup 6 0x2a1207cd03f232613d48bb40e58dbe051c0d6408b80be00142e080e50956049407c86970282304c1ed86ed14fe31bc5e7955d036a022a0a0c05f000a0394255812501f21a5c35c856b01de319c76d84af18c504ee25790a4824b15f48ea959d074e05ec212855501e2249c48a8923004e07ec04a964481f3017c07c81250d2e335a092c0f909e21b2c1028c7481f3017c07c96150d2e04944bc8c98824b017c34b86cb2c2a001407284ab0b8204945318c8b175a317c0da83d9052e0c1420086bf02761e945088ed4827715b43f8886b1901049602f86970d961ae41fe800500be039425585c1040a29542918381062503e6002805f01ca1a5c4ce40e58afa10bc5d880f9143a02bc072855502f205cc1398199058a10fc02994b5093d03962178bb1015e154c0bc81730c31017e072812500be30341758bc881cb049407289ea80bf017c016d657005a05cc3908272805b104436f81e9028600b42a98254824b15a4072805f000a16140a0812509e2351cacc95a3027631e444189d5175a322c1d68c5f0d3e0f5c25991b9060a0ddc2d1813910dd04960a0805f01ca16142b480050bae1ae4b6084bb02ba12ac0b0815f024a3ffc09c8243198a360c259972282bf27cc0af89d482c300140ae84ab0ad2487c09c89b102c21fcc2d184b328ba322a0b0c7d71b0505060728141082a5ba4b62414180be039420a80050b3e109c35a87190282055435090cc82bf3ffc09c824282bb1e0421389d5185e049664f8125191505565ea82f713e5050600289bd02430bdc5c940e58b82017a05ad5e90ebe1fcc29483310bc1017e07280b500be2f24ac78cb880bf02d402f89ea81cb29e405ac05f016a048400280e50ebe1fcc43085690bae351c3ab89d4827730bc6a38c4c824302d402f8569000a03943af87f30242412417b8bc082431f9cb3d87b681cb57a44de8d2d172502d605a805f000a250c5318d4712ca04ec02f875b14fd02d605a815507fa28ea071c3932ae102ee49b895a816b017c00280b50176298a06bc3911d6d02ee3a486b912ca56f409040b5945a017c17b895a80bf00cc25580b50ada0f6406b91d502f6103c2c4805f072202ec28c85a70fe61d7c0e281390352026c2d740bb881e038a02fc03300be02ea06bc0b50066017c05d8d4709560f640da8c0d1792332c635830501ae1fc4b608ce681af31ac20082970f4a1bb4b0a8cd08177324c05d8c0c816b29e402fc03301ae167c02f80b51a8e12ac2b4961501c9017e25595e90ebe1eb490a85690282057402f8c9e82bb568c2558563114d050625595e90ebe1fcc43087ad242a0f642b486b90b4e1464293815d0e46105c0a0837f02f623fc5ad415d80be325a0a0c56317ca0ba45cc40d7828215a406b4141828229fc531959907f200cc0aac4ab079e250c2b483810e050506019800510c21fcc3af8a2d0e3e0ba451d413b8a7a048209ac005149503be29180ee82531afc52a41258966021a090c95b14962a1449b808681df0ddc45c40e5827e5b040728c6f19ae039e1bb951081cb04fc25d824300fe31d2071c17b11fe06c479a8095061a192a06bc0330956351c2cf945d12ca02d453c8013145902d60198d4708160e440bd93eb075e243c79a401394fe2a1452a86a106ee1afc009408d8a360d82045c401060a0e1a03fc30506ee1f7202fc4ab07b2198c02f91d52b460e9c0bd8553245e0a8c05882c508660c3409b8139191a07243b087d91926586c64c405f89562fd41ec8c9318be2eb409f8401060a0a5c02f8c992b320eb4a4a869918f20ddc47785450f2e150c3d48d2a80bf017cabc80b111d9017e1828b5706ea1f7202bc39725c900ce50e8124802720acb84400d815e276407b82c52a56009a002c0131302017c18a8005095600cc00689610026056426480030b16058c29196ab0fe61fdc3af91cb0f920ba403f8ae713f621ec37683df28da5c240da81c70c921a6405895a915ba2b7c93b8433088e12bc242848124a64f7c02b84bd0e7101fe18a8005095600345048315072e0f8c0028003095600cc00689612d561fcc8e088931619017e006808c80670c5400284ab01ae003618a80050006148c0098981001a017c0198315000a058c3348854801b004c4c08315000a000c2c585a70fe61d7c0b1840521aa05a43f895d501ce038c075805f0066004c264807f080a0c54512966b03aa07140e388a9001901fe17488f280bf0c5400280030a460c540098d570066001400184f100be15ac2b6946f0269017e18a839707c6004c0028163080a056486a816500be23dc1db841a80bf0c5400280030b16169c3f991cb02c61014aea80eb2df20f8c0098d570066132402f94e30d3201fcb8489e280ff26644a488470565017e20290d502d65be44e380e510a20aca019c315000a000c019852300bd00ce18a8013130200cc124800502c6000c278856d02820ba40e68a1e80bf0c540098981006609240028163080a1324001858b09e257542d390d501c61fc43f9816b238e1d7c03f82e9149a08d4b8380b500bd01fe0098981049201fc50f40339a92004e18a80050956000c2c580330242004ca028a0113ee1d1c503401382420c5400280030252148c009808b062a00140b181210066000c2c585a70fe6472c077813b05d2200a09dca2b144e1dcc51040138116048418a80050006) (q (ReplayFast.packedGroup 6 0x11bc093414f95162b3c5648ac5029e1a6c41d872b1341023629c810880c3081402f8061011a04242c796730a71042654280b519a1023602f820500c259cc0028c5307be163c00285a70fe6472ca668c4680c359cc0028ad1161a28245818adb153a04fc030407d94122c0c54e8af3027e0582009c0850f22017c00282052ce6042400980b500fa33240ea8afc80fb59cc2c585a70ca61fcc3af848a802729e453f800500be021410281090d3e1ad40098391150a023409c807d01360844abc407dacca286c0b9807c802759cc009410994960f740848233188d0426565858f021108ce2c583c118a5084609981a8840b517404241eb93fa2bc490a8aec83ab163c29c418d8bfa1aca0b0c69f070618dc2699550828f1a7c1bb86e8828b060c8ed40ed8b1603b2084cc4b0782310a076c523130503ae629814518e9030629b81b0810b051c5d6805f028e55fc084800513aa02142b287790b5216ac2b5898a810b04240a389d50182021464040c1800a017c0758109028e27540c6957f0fe2471c8a1866300d62fd406080ed0a623204364852d04ce4142076c1471916051c6498569000a03ac084805f13aa0634abf87f1238e450c5fa80c1185e0f5c3f9879307ea525434c825129d60e9462f81d5119a2d5a060cd7d092e073462f816102a6072c07680d301820bd40bf8b57072607b4ac94161892e073462f83f5292a56849a98c8b02c2038c17a8b5683ab10341c982310b7617d4b03418d80be2ba40a3c14703aa06340428bb6831b06340eac1470212266a0c6c14700be1fc43fe87b11562471c1ff9289028e0014b898b8a828f0bdc0a38109000a06344f2884b0e96277a0c6c7fd0f620ffcb8989bc82bb2104430414fa99a2b3a0a3c05f021219120a1c3ad2c45049e35094d9256e1362084c0eb09220ec468e81432cae033467b858500be049c43b812f011e54640844127a7d223a409340f78a624812075c0eb029e051c10240eb800a05740a3814f031a08440ea856d01b603dc0e395d50a5a31dc63f80eb187103de002815d028e053c02f957f031a08440ea802901b603dc2be856d193e07ac11985a903961fcc924875283ab15b406d8235120e03dc0ea42358ada072c119c1eb059a317a108c147029e001461780b51925071e2028bf4831b017c0a38ae882d34b2c00641618b1e05940c18499092d053e5318147829e05a40b0858f02ba036c1ff81dd238e1eac21a8147000a5c4c4c6414f82c2017c0a381690ada163c0ae80db07fe07748e387ab13521da43af91b72da60f4cb4481b5000a39b415282ab0162598418e8317075606340a78dd082c3060402f814702d2058402f82f70b7d05862b681610fe6218a0b0c56d0ebe56044b9414782d205740a3858f01b60ffc0ee856d238e1eacb4481612e2600145c584af171105861ff83d30b1e036c0ee91c70f5626a43b4875f0ada5b4c05895852e2605820c6c49b1a9e389a0b0d1cb000a071c3318900828f017c451816900be06342b6814702c21ebc3ed85ee82c3017c0b08211045b072c006421189ca5c4a0e5c1751229058602f816082d305740b480db0b1e0ffc0ee91c70f560014b898a4a82bb05740e58a63040b2754645958f1759072e02f815d040a15b410881cb15610846102821102ba0014116843507fe163c1e9856d1096260a116c43513790846102805f0422563c57d421180be05744b94205945a0bdc0ae895a81d703ac5f4928f0ece5572075c56d0b1e03ac257876d1db1076eaae852d0e5107565fa8c8101d6322a0aec15d03aa2eb402f957f03b607ae64084af1915076e2b685a90fe61d7c738970683ab0574531417382e6292a0e3c52d0dc61bf461b418f842a2ffc1c089a482e7080450d415d831e05cc2b6858f02ba1d7c3f985a707a61eb4adf80050a5a480a0e2c56d2d5505ce535818f0a5a04d40b985ab095e29c20c7c05f031a05a42b6815d0ebe1fcc2f7418180be2ac2075c40501d612bc404414586e605120b9c3ff0e0d051e02f814682d3017c5044161816a2c0a0aec56d1ce25b4a0a3c00515a1014e02994a9104d04960028c38817749bc926408b8a6212fc2cd817d0a1e4cbc31681bb0de249c424380ff2e4a18041ab9489075a524a02fc05f0116355c09280bb0116351c370408b811602ec24b95a300be02ec04584970b3605f49978531097e143c09281bb0a1608b4b9286012966124c7d4412580be022c05d89ed0a6212fc6a389d5000a26f41c081250c02063a092c7e71a8e19ec4ad89d513920fec42583128177017c05d8d572a6e022c01684ab024a162c4cd8bd50d923b8a092c1410d920bdc2c58ee3193d02ee09280bb028e12d45db4147828e15b405d815d28ba05840b1c58b1db62f520b0c0bb02bf00145c9415d828e15b42c581250b521ff43d880bb000a2e4c2788bad1f960be41789713173e2c845c283f902f6592c11880e30e621a54363867705b9051e51680bb828e5174092858b01160014772858b14962a142b580bb1db5051e09281470966162c7728a70828f04942c5958d05ee298a092c08b1336022cb8c8005024a51742c589bd13e61b0476d4125800a017c045971912b626f409281418ca627ca092c9d5024a5aac4e482e90fe605ec8ea89af0ebe245436f85552e0e10fc0588da2824b15b4b5587fd0f62158c4ea40ef81de) (ReplayFast.packedGroup 6 0x1cb6096f9042a28ec0768bf4811b085cb8c808d135d085ea2e86631a461a6400980e71072001c8f38139048227acb608216811b1014009866507e620e44f5895b0a36023486a89bd02d62724400898905da275438994a2848b0fac1c681bf029e0c1c9eb8e8311a1023628d808c848315a443084bb0a36264a11dd255002508d68de80128467194c41c40318ad600c210dc6531359084628195e8840b18941b541fda9d64a2462f41db94c6076c64941eb9fe23fb42798fe683cf148425641cf8d7652b40e741e5881652320edc51b11b907661d7970083ab12ec29185e083a71afc62f41c7a4ca529403b81e4837b09cc0f341bb83ee1a120d7ca21147a080450741ad819e199c141940c832f1fcc90f87d7156d03d607a8fe100da04b20c9c215181a485460c40c7825a04bc07880f5018e09cc47a41818ca63062076c3d90ada03b20b9c1af0f5905c61f294da806f2b4401b858b000505860b0801282c70e5c913403795d22c34568834d006d058633380cf129a4c0c084415f871a0bf20adc6650c1d042633382bd021223f4067815b24ee096c095812f0912539a0adc667057a04240679426829f0e340c9413b87b20c9209ac56f09ad049e1e788ea824b05440ad410d8a320432084c9292cc9039e1ff81c681130fa412e408587ce074a030cf4111e101762c7859480ab06f40fe40538376017200dc21517b1000e18a80028027014c5db805300260154102808500c2163c00d856d03b6057a042cbcd177e14c4296813a80ab0014042805300aa2e24329945d17690156042801b00a651742b68055095e2f0202ac00502c62e4a029c00500a6015404489df2b1e567c3b2883f040a039c8fe8c3081cf2774ac78ca48113018402a8053000a02242c788b10ada26f4296872923f90226030858f00aa22c4029820513e5015602980850026355c002805501ce254c51f955d107a1f6c0448a6481cf01542b5805300c2163c04280131aae001407387f323961fb452540e78b5212d427e4055810a004c6ab8055150a54fc0424055810a004c0298d57040a256417a8a1880a701842c78085003615b4029839b013655e402a966880a7018400d83dd0ada02142c7805301ce049408487690fe6169c28c91fd0d3a20ec41e90f10f2a1cbc09c9707016204ac06d81d903ba05941d28403035a0dc41c8832104022d02092c0530249039e0298061003615b4042858f000a039c093814f0b4e04d482e82012da9053e3f9875f2e0e10ac09ac7131969049e002966481cf30dc0938b3280a7018400d856d0b1e004c002805301ce0aa4084c3dd0e1d039e03083dd0ada02142c78005026a14b408485a70fe61fd43af872b2e0e340c21587130d02039c31b8b74826b15b42c7852d0b4e1fcc3af970708561c4c6294127ab7a0b9c10a401b810a004c6ab8a6b010a081409381350026006c6ab8a70826b02140098d571509049e04280131aae04d202ac0b101b65c1c3ae875f238e1fcc0ec85a702ca413a029c6bb295a353c10c821b28120154029800f0b92343a073d05506320c7a030c05f15e6081402f800515a22c3400d8afa8027004c5e480e7002601840a7858f024e2f520a7c0131426039c04283e9000a1c4ca5d87090846528cade8013016a28b490f870b034a06840cb95a12c2e099412291b1078a2c4a093c3db0781039e009815e811b0f64046408787065a3a030c181002700140428061002608140438c470b1e1ad4073839b1d6233442c683770871039e1f38005199a01f6668807d1a4d021e030805f1605004e0308085000a004ca2e80872b1e32dcaf28c3a810f59cc5218a770ef629b2009c01300c227aa03ecc4704022daa030c569010a017c03083e700fa021c102852915e6163cb7c88370fe6472ca4e8bfd2ab20bd45ae408780fa15a40028527096a081435a80870b1e168c3f991cb293a314c34f90ac810f0014102807d096a0214030805f01ce021c09c933e810f149c0438b0c81cf15a456783df299a20f43ed886b158d021e32b808680fb004c4ef80130a52017c002820501ce01f42c78127095e2792093c08713e501f62b489bb13725c2441e87db10d626da030c52900be0014102807d024e553c030858f2b220f04534412780fa08142b484b51116049c2c7814f010e2a120a7c0050e8e235a093c05f000a281c4fc801b13fd039e4b18971003625aa046c569027e042203ec01300be00142b496f70b4e1fcc3af84d080c307ac5624015802a06ca009c935010a1e440428205002659cc030839b013601f42c780e70306101c0b881a9075e0f3409c83690d7a02340848a850d3a557441d883d0e561f6c37385a314f2049c53541098b1e13bc2d340e780fa163c030809b010a0e6c1029673011a042407385a7242a09a43f981650ebe133c0d440e7840a0214046810907ae018404d839b2ce61a7437e883b0f2a1cac52a8377060a0c8a046c07d0b1e08140028c5307be053a03ec061013602141cd82052ce6004c02f800515a20f5c03e8183035204e45868a092aba20f4397935b039101f6b39805f14122c345818adb027e039a030c2052ce60214009805f00c20e440c1840727d60ebc1e683690d7a01f42c7808d00be08140428061080e004c0c1839127d60f341d783690d7a01f42c7800518a6053e1e08c4680fb001403e814e824f))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc43289c4802f000c60f886515990016046801701da001406881531819005e046811d002e001407680d102a60bc4497411d800a03b4195808d01a2054c649408d800a03b4046811d01a315ec2cc92930f6646e200bc005011a03b42bd832b29ae166437b831507e2052492a80d12372005c0bc81bd00ea01dc0b0842d05e2275c1c088ce82c313c436586b50fd6074c8909047231213d48d681a5030a0d248a540ed800603b460b4151800631ca076c0ed02a102360468c19000a058c0018c17011b0234178816082c71c442e8416182c20014a6b84f10d960cac44a4161811a0bc40018cd902af000c28e408d81ce24e44f94005811a0d34002838102ae0bc4b458c0d24aa5ba20abc157000a02342bd816124aa1ef20b0c41513d6040c09c880b2d89055e001808d02ae2afc178896e82af000c002808d1df6055c00183db07020bc420b8c050f56471c944415780060014046815713564954174899682af000c0ab815d05e2302a0aec56f1155055e00183150dee1ad462289ab13ce0e040a389c505da261408289e107263f92046c08d1aae055c0ae8b0282af054404683e70e2e528c6ab8315000a1bdc35a810502ae0574402869d0e2e3fea0aec005011a355c0a883e70e2e528c0ab810529824b3c0d081a50a3e3c420abc4f10d960c5437b86b513ae27ac08286a101c23fe2069c5350af6054ca928553261e097c44a806faaea07440a981cb01a605fc0d5806f04d90546009800309e23ac437741418006571208ec139020712ec28f8242800b001460c8939000a03be0018c16800b001417889f312720014076c2f101cf000c4f84005811a46f400289f317aa0bac60c40058b0a3ffc00287150b72069421140058006355c6678eb1000902368de80d513a9021e06e84fe8063000c661401380063272003c003190d00160018c73028e2c2a001c013000e000c3998004800f004c0188003000a0fac003808724261fcc0e24087800e15ac00981610006552411a895b14120474531400780260014001954902c200c42c58007010e15b4046805b2dae1b2c37296c1000202c42d383c903a50236043801302c2000caa489f3161a10d464f4087802600c4002823500062a14504805b039a295202dc6f100aa0912009c16101da000c00995bd01ce016c6298087011903b6073856d0006004c018805b137a30bc1e98c41096641243f987f70ebe472c3e496d3236e02c409c86e50cce314c8ec869901da311cad48c39086614842238119090103b60c9803081cf08d4525805b80b6021e291803080b7058402d808701ce15b40188ce70fe61d7c3dc80b10026000c21080e70062339c3fe87b10ca6327c2b18c7481cf00c411a80ef14a90236001883907ca17746734087810e0232072c15701c9023602d808d0026001c001859f0e3200c43298c9f07020be45ba8cb5118233141c98447226502360a0803080b7016c00180130ada00c467387f30ebe1ee405886e480b7023411a895b0026039c3fe805b0f6229542b18d6114c5039e11a89370b55016e0738013046a256c11a800305f2286c02d96390d46088a073c003002608d47438a62811b0234073803103aa194c66840e7846a29e4542815d006102360468030816b0bdc558408d846a193c2c585a70fe61d7c046800300260fcc14c866f016a47143dc40b5802608d4327858b0b4e1ff43d880030bca2044504408d846a193c046875f0fe6169ca2e8882811b08d4a2e871e810f000c743801280bf06e40a8838d27ae007443e4037853210343a18223053210343a1921d047e087c11482be8007000c018c01302c220e2001c4f1000600c400983e51445000e01b800302c200c42558bf5002606040188a3b000612ac4d7856d180e41243f9875f0f7202c43338793079e162c9e5818f0d320e041d28102806f08ec0188003095630342b4815d10c212ec28d8197183100c600184ab0062004c0b08232806300c400184ab062a004c0b08839006e10541fe82f101cd00de0098003006e021c73d805f011a0bbc5ba408d9ac2004a02fc16100bd021e0b080131072162c00184ab14c6327c4ea856d07e619bc9e5869901da148c3f887f30fea322c3b892430fbe1d7c39587b9016232040f38447010e221c3388b570a82196c27d80ff05861af411c81d2806f058400988390b16000c2558037011a51745428cd1198a146c2598210811b05840098839193e19340ed405f802627546b089f2806f000c25589eb016a256a018c003237a017a001c1610062000c5604031811a00c40018a090006004c41c856b0dee148c32996ab006e2b440b187f28327162c1e0408d800625cc586945d05e22ba2018c031000646f41758ab0806325cc001c003002620e40c98031002620e404680030832471c3f884051a322a142b68251198900c60098839000600c410d8214806302340018405002620e44f9895b0ca600c20c9c1810429000e046800328ba26bc51d843517e9000e009808d000620e46b096d7080a039c20c91c70fe20bc4076c1c514c5039e4ad89d501da26f2046c23b0007023411a8003032628ea001c003011a08d4b3996f901ce59ccb7c84190ed21d7c53c959f1792001cb6040e78a36039a001c08d046a20344d7895b13e60c5400184050061039e41c8012811b085c046945d01aa193ca2e80e71072) (ReplayFast.packedGroup 6 0xc5d4425180062f12122c0031671090e0018b1c8483000c54c423f80062d4a11dc00316e108e60018a5e846b000c5234233800629d2114c00316cd087e0018a168437000c4c24217800612e210ac003198108460018bf0841b000c61f420b80062c220a9d57502a6072c29a80b909aa257c0d542038de61bd405941e784160fac8fa82e327ad0756333962e830301c4925416d800631cc1bb8c50829b4bdc785414180fe004a094c0db039d031e206855d001901fe00180c700fe04a40e18c4914f6334c1c091fd106a20fc3cd87b113520ba45828c0f1e822ec463681410fdd04a603f80c7025229fc0b694bd29ae313446c838105d2079a094c07f189a04a453f8b07070226a43d6875f2bd2332c29a9500825301fc1018c4c80ff01fc06381290066051e00188fa8253000c0e181611506000cb33920f19b101fe09480c7028e535c46c814d297a0ba403f414d842205b454241478252535c46c816d0302314a094c0c7041a04a40a3814d03aa2c320a6c8d506a607546688c7503960ba40068c18828f282454287112a0214d453c8a7114d6111c1c0814714aa0ba451d88c122660e4c0a64129818e08341c0812923fa20d441d883f0f361f643d88b1705e626a41748b03153a2b0429a809b025e04b46da80a503f606ac49381652a262b6a094c0c705d228ec094821105e605a450d412994e214d400681cb0d9604a453588c117bd083e03b9382841b08346298711188230e422382e9214623045ed420d94962b441ff859303fa2cf41c2820c8407335c1c08a7f23fa20fc3d889a9160d07d615b90030001076e0018a82818f07d40ed80c719ae000c66a8a7f070247f441f87b1135220ec3ca8b0729ae166463782031102332a063c0c703b625345ea40c783ea083c2b991fd10761f6458b8215042e000c667800317a61e7c60b82ed16e6026c21280c702821464463421780060e048fe883f0f6226a45854215841e47f441d87d9162e20d40da86ed042a52f42cc94d704061e6c1c083cf181a31acb8786bf059508561c0820f23fa20fc3d889a9129a2ac2108ca79127e2952107c94d14590836b45817387fe15cc1e989a90e6e05cc3d541fdaaf259a405880db0e824d5c72f41f5929a2e4a0f3cc09182220b45f2407f97ce01fc60641db8006070c0eac711022a540429a81d18cc60084151860b245d073e6838e5c81a700142eb893101a506f60de87891ab6451436e91b2837b1a643ff8d5b23521b8c8a3419785be25da0aac003188a1ad486640d3a37a034a09ac26b031d04960018911191d04867df8512823b000c75a410d923a043408e88c308e245a208ec47d2db1040e0018c2b0d3e323a028c0030d6a014205fc003017d03ae229851281a7000cac580e681a3000c935405f80be000ca3840bf961607f466140b580062ea4a9489d0811b000c0fa8c2b07062d4a03ec003196501be1068117023e3c3202fc00313a2265c17489aa80af015c5b4869d1669015e34d869f167500de78580e6802f000c628800b800602fc408400580160fb400280570006002cab583ed000a005c0e8805f006e1eec06840378006002c00b80372ad60c54046941b13dd017e0928896802f000c005956b07da001414c87c500be1eec18a8017023900deab4800b800a00dc005807d237a01bca6081391aae314c5c98c470a3e04d4a4e407d801601f405a91bd024102d600589bc80fb002c617402d8b321542005c02d000a002c01b406fa982102438a9541034a16e2016c06f000a00dc03e80d301d60e04081815524aa00b405a4155805a2b6c49f8b02820713c436589d712e6233c20889eb13ca14d40e38bdf13bd03ae01b800501d6040c58687c503a9040e22b94df016903ae4f9845712e5034e03e84f1006e01bc36580d301d60ffc2c98381079e13c41a9968b00021cdc635816509ee13e40a985350356404484b40d3927200da03ec06f03a613c40e2406f81a600dc49c807d0a6a054c2bd806e80fb055401b893929ae1ad403e89730d3a0e04a6b857b1606040c09c91b907e22ac417a8197153901f61ff8005006e24e435a8155070215ecb458439072621345e481cf00f9055601b8939037a49540aa41d585ee2f520dec3810d6a27cc668869f0a3e41f485b8393034e2dd479780811969034e01b893903aa2754069800529ae15ec0de8c93175a040c09c929323720ebc1d882f516ae0e4c4148e8325d501bea92806f0aa6590a0eac0371272327a0e6c6950cee1b1a0e2c6cb000103ae1e7859301d506f61f891b90272040c64941b98b2606dc3768260832f0e4c83e403782c2000c27880370ddd064e0018cd8831f000c5b9418580062c2a01bceb1000a21340168013006e039c17b8003155a0e042b087ab238e4a245de417980062f4a076c2312c2500de002802d0006039c01b958a817f1eac8e39289198500de001800503720fc414c8cd916161b5433288a50dca0d4caec820f017e00dc63940878006316c1a98ae4800b0014076956b17b603b4ab5800502f226f46ab832b2ad63ac45688c47010e308a0c0cc47127e308a0bcc0ed000a05e4178956b185d05e6076956b000a26f20b1c51f026b4adc09a40d18006274406889e682c3000c628414980061eea08ec0031302279a046c003193655a46154017811a005a068c003127e2712046c0030f76)) (q (ReplayFast.packedGroup 6 0xcee1c6833a8753042c0694115822a070a1cfd501038500761da801c859b17e495a40d7881a035a117c19d19e901a603485cf045d043680897170219090e23680048007000c16682ed04850e0ea34816a8493092438c41f583ea20821c0c4b10009025e0b594870d0d024604b8091004d0d8666f899c86b72d3c507813f1661027e04f800486ab5684931435399e204b211ac23500090436086800486474044191433783860cf2194c3c30af20cf216dc44700090ace34d84b68503275c4f6426b83a60bdc4aa42498dee005a11ac3552af63d44232912483bf077c00241ff8556110a0fec60d1d4a05aa0b8c393066d05ae413800480fb1334002406b82920e0a002c07d126200140b88391259e01f2002c07d190201ac65a800513be537c0ff400580d632d4640800502e201fc124807d02a7045438881d080d7320403e8cb1000a29ac0b894d715e60ffc37b920f046a05ac61c8b5f06e20d6c5db82f703fa277a002c171000a3ac46404005996209ac5af8005196a01f42bd91e102a60e4c61c83810871001603e826b16be15ec6588005237a47840a983930136488c90f806b187232b426a844507021a7c11b88df20f909ae65882352ace001211accb1196a01f41c2816b15e6535c0b841ff85ee2eda0b5c3d500fa0ffc2c9968b0e6e32b40b58c6302a629ac907817282a7054c00241c582c20a9409f81da835b13d484f417da8d25c2a01bc12d006d05c60e283611961055e25d88351076546c2c840ed881a03b2087d1bd021e5c6c0684127846a0acc1a98272821f06b48e083b902e103fe4af84c5045903460738149002e034434e816081a303fc07380170dee0524068871906260554866859b02fa594c99740ff81a2037e6a3831281a3076c0c280d101ce05240b083031a0e07743b491cb23fa005a068c0e701be00c205fc3292709005e00b8193023a055c05ac2f9031d022e08580b4802f064c08e800b002e17940bc82f702ad005e1cf945d02920c4c04582b1021d002e08e810b0326517406986630752034405f8699021659840a4801301fe22940ff8017024e002c1374017802e09aa093c12723e6158a07fd3012aee223c0bc40bf82925174a4a83cd00260bf43d591c7017d0346a2e858301fe480406840ffa8ba042c1a4866305b60a0443f927d06263c2c341828d1d7619d403e80ff07550a0633f8f0b05020b7a16dc6630e1a0eb41d882db0d120e5478543ab88a2207c8e943a9823a064ca2e82b100250e8e1a49080873f042ca9f80d28597096c17582ca871f0eb4170411d86de064a068c0d1002502d608e80b486df070c073434182920eaa194c08f08120efc1d8829f0836257c2628328851b18a4229422d811e0ca20efc39f06de0d041d18f6c83231734ba0413b8b8e4d4a01dc391259e51bc0b0946f007624a43c881910752063c0bc81db040204ec11682a48077582c1c7823103be51bc204841b241a4de41d8803a8323077ca37840906e2108c20d920d075e0ec41e282311a6200ee414954301e6189c33f828d007608840c8937a878b51bc1c1c1610706063a1e1c5790385010e10c86bb008604ba16cc5c7263d077e1c8840d28fe108c0ef871703b5077e97283e90846077c38b819283bf0f0c16c92e50762530c06d840d075e0da40b28f01079a108c90684370e2e061434e91fd106a20ec8e3879503be0e941e241df9a0e077a1e2c18f119a05e21e1c4230e2e51bc0b042d9881a4b941d7836706d20b64099812a87830fac1f985c686ab449c897845f1ea90b4e38c830d2a61006e00d82f104c10ade175835485630bc4077410f84c208e4158810f054d014638c805084370ba415b82d305da086a1d5c26104720a9c90a82668753070c0c943a386de118c7c2436f873e0d0423c84611edd0d0623e847b068101ee03d836f0efa534a1cfc9212d4211fc23491708717152ca0e4387aa2a13821bfd31308850df644c8b6e86f701fc3f543798aee1d8c91785552a2d0dde2a693ec86eb1f94ab043738aee4f84a92436587fe483a0e9c1d319310d8635f8c6286bf0b140974357809604ba19dc3070676547a1a6c12300290ce625d949d246a13ea00ec3c3003a0ce2042c08506990d561778242869b1e441a3c0050bad059e1a48385068e059c0c741558e3205521a4c013067a0d1e1c08160867b05240734337881a08c40bd964b2c221cc418780fb2a861e2c111433383ee17a2155c5f90bfe1a22105c20b0a9e0aaa17ec2e305fa105a198c37d05610cbeb49931e86570ebc9ee432983361cf2192cf9b2d35091e047809b048d0c8e22793b528690c8610880070cb24ff218fd0b309ea426218ec40d0d8a1aaa001c0031205070e00181c2862f000c30d431380061bba186c00318890c1600196668607000cb2843018006589217ec0032c310ba60018e3685c7000c75442dd80062d1a169c00313550b360018b828597000c55f42bd8006305215dc00315010ade00189d0856b000c66342b380062942158c00318b50aae0018c708553000c57f42a78006323a152c003199d0a860018bca853b000c5824297800629ea141c003192909de0018cd284eb000c66a427380062812137c00315ad09ae0018acc84d3000c57242678006326a132c003171d09860018c2a84bf000c5cd425d80062f4212dc003155909660018bbc84ab) (q (ReplayFast.packedGroup 6 0x20a41d541d5822e3f4a0e6c29f05320362029c02d033a069c04985350a6656bc085810125d60a7c0768052838f1b2c4e6800081db03b407181cd1a61014e08584970d96035ca6f81770d6a014c0728000835b0b5c0f94053a59242b2016c02d00a6535c0d681c70a660674b1f8170835b071c0d6805329ae16640168533253a102c0b841c78c0e014a0d6c053259e06b4a6b802d02e106b6299922882e31b2c4ce800105e2074a07ec99d00020bbc44c4053805a014c07782f1021e004a029c02d02f20bac077402d8822042c02994d72b3200b407e92cf119656f468880830002226417a895481fb00b402984112b32535c07dc10b092e1b2c00081d305f22262016c0530822566401694d70bc6075406b40e58d7e0acc63a40d78d9609ac00040bb82160cf413082390692064c1a091fd0d3a20ec41e90f10e561cbc09c86670e820ed405886eb058214643ce80ba80a71d2402981710625014e3a48313038e05ecace80fd01f6035c02980e503f601740d540d782f6071c3a4810b067a043cade839101ae581418b80e502764ed418681ac80a7042c19e808b02aa19942528052838f08740b8810b2b3a03ec07e91d50a92154c0bd8749067a104429b81c703f6072c36f824f034e0e4424b818f05f2020400382db1e45093e08581a921a200fc02284ed049e022cade813b01ad093e19588a502760da2116c22d21120f3484c422d87b60fd484142279f4e0f6c7d6421d8e920c4a109c59724e1082e3479241066e1ada0f9d3b506d507c6007844283af4c4c85290b303420f4484b40ffa11203fc85941b7834e067419241a1a022206c0964109a162424c1f283c5021243020cdcf8f23320f4c8c241638ed2471c91387ab117504f613e827f03bd04ae6a993150bb61e62092d28f04b1028e35a8f2e8013164c1ff81b707aa1bb4a65811b037220d441e813d238e07cc3978e4703ba1d0405180090e7d046e0b194cc82135c5c85140b985ba08fc16e833081574c6c2ba8627023501c6299807e80bb004402e81a70c3d004602e81a7126602e40228011013a01c402e819b034e068424b81f52a4a154c0eb821c802302e40228011015601740cd81a70342023c1bb838b024a0424162895f025659fa05cc011015601740cd81a7034208b405c839f02e64044105832f03e102e60d081a700ba08b405c8227042508b61c5931a844f16d4a6f85552ba6368a109c011015601740cd81a70342084c1c682272ac20872113c1a1034e02ac0088213071a01740cd818b043b125c80886cb03e9084e35a81f1960607c422a41ada16e06b4816420b8416426485983c7211107a60f483e507e242920f4d0870772421207fc243214d02ae07f81e90336069c05590111fb607d207fc1e9202201740cd81a7034202ac07f81f504160114a9285530d96075e0c885b9071a110c388813b273102ae0f481d70155082e10583d707e2420a105d0970792421a055c0ab092d07a602e81a712650716a74818b8a961f94a598806831343cc87683c721cd05ce2cb838b089a0dd2095c877044d02ae02e81a70b7254942cb85590aae154c04780950aee02e40cd81a1073e0424092895f058a02bc9e1814910661a04274812b015605cc1c6807f07ee0d645ab8c9907be13aa0b9c39d08260c9c19683ca82930e1c1b94125ad36215c1ce40b980ba034c0d0857b23720ebc94981a701720e2c11640118342069c0cd805d024a43bc8fd81a1034e066c02e81250b3207a4208801121dd04962cc81e9076e43bc04a8581071604da07fc31f2055017602e839101d6039c079c0b5002503ae0c781c300ba0e441c681a7034203ac020871901e60ed40e180ff21820b640c440ff8d6a0c340e2901e81e7070c04781a703420ef407982d307da0494179825081d703ac02e838d0386069c1da80ff0d6a0c348d389c1059a45fc8b583c5232103fe02e838d011e0e440d081cb028203ce163937e81d701741c8838d034203ac1ef81cb0506257c03f80b926fd03ae1f683df05690176189814901ce01741cb810f2812070c047818f0336069c0d0821d01fe05cc07985c701d6498c1ae40eb8b8e4bf407541738d6a0c34469870081ff50240e182d903120c34166817301fd062625f939882e750240e186b5061a05cc12183c7272e45d20b9d0f5049e445207fd0e9049e4432079c4bf09d215240c4405d8292039c084814901ce000c019818f00260174179825a80bb0524073818f076a000c1ce801301e6023c04a819b034e06841b88017051a03fc1ef83ed00ba508c10e851303160b7c31383b7075a49f412b821280bb0c5402e8173056a260414b40ffa1660e546a882df0cfe1dd2079c19b0066070c0478095024603cc43b954d0d9e03fc184820b04aa09bc14e893f0551082e15d820b04ed0956179825f145a153c1504003831e000c12a82e7042105260a483fd831e043c1fdc2f502f10fe608580d0829305241ce400588ea00121fac47700090fc623980048103020400243ed8a5600121f3c47100090f96237800487c311ec00243df8a4a00121edc46b00090f66234800487af119c00243d388ca00121e8c46300090f3e2308004879b117c00243c988ba00121e3c45b00090f1622c8004878711f400243b988f200121dac63700090dd6299837483cf0e640f343ab81aa5b12034c61d00d1) (ReplayFast.packedGroup 6 0xb92012c0250a620124085833d003a043c01383911d6214f4186806700b63f640ed406784ba0bac15e80890325016e1328251242a28b2013c0250a620124013805382160cf400b86f70d6a0c340b6907c804f012400b86f7004a14c4085833d003a069c1cd805301450096024801d004a0e441894025804a042c00e83470092043c016831327d6101c1d7836706d20674013823100cd009e1fd818e804b01241898049003a14dc0858347067a043c9f583e92e5200940c8813b1f7e016c0d1819d26f218bc36384c1270e08f46d6843f0139009600e93eb07620ebc2118025046234c42e1819d10b9009600e8049005a4fac0858537039600941a3810f00ce0674049809926f2009c31786c709820ecc2be84890b3902060b0869d0325012600e8049259d016e085969d1e16523c0b540498a66007429a81a7072e0e6c1c880491a22000407e889908120204b8f86b501ca3cba024c10b0bad01067b383c51ee500e68b29177079a3e0200ec049008214cc29a801d0072021c016810b2d3a3c2c02d8dc902163c2c1d4969d005a035c14c966125d64d2c0bb80750032199c08481a90cfe0a1440e4087809201042998535003a00e404388c102e1029e85383f52109021e0b59469051e021c08c8113044e029c24a89e8810f3ca40798f22809301042998535003a00e41c9804900ad01967b883c51efd01260208039003a0194016804900b7042c43340498c7a0e4c299853501da08c4965817f051651a40248221004e1f0c05680a50f310126085804900b5019631d8393021614cc1d4802d00ca019c0768777046206649a9828b113a21a4414406782165a74a3d8f0a80cb18f431d820302161e3c0af81e7046e053202bc293052a4ed41c14041805a042c00e833d0752093401c834900820e4c0cf81a5002e1bdc0338f171e2a04c40718f2300ae3ca492d8f1d00ca184405184c90a62125c0938573010e0bc4171822b0efe1d3c90781e12dfd021e043826081470c3405140e3833e3c5c0d28f150726005c37b810b067a038c79480f387a23c92071c131049a09fc1428f1d1e3620c400088c91e5e03cc1864067803a00e4085833d069201041c980170dee06940cf824d0232047c03380e304fe0a14b4e9027200a4254831905102620f3441890850002012c464934b215a03ce264862a81c7089c116849504921a22053cfc707b63f32033c11f0072015c01b969d214e521c1fa885b0d05015e00e803902160cf41a480410726005c37b803719e214c40aa40419e3e047c83a401d80ae0104299806700ae042c02085330752007401c802d2d3a3c2ca68930107d603ec19d810480cf0e3407d405780820ea42998535003a00e428c802d00ae019c0408f2e80cf2cf402b810b092e019c07194df16d623744fa815d1431019e5a788dd141d015e02b8067014e03cc34f8b4e81e7537c071c2f71641029e59882f729be2c42033c05705f20bd4033869f29be2e1a033c2f505f2537c5d24041803a00e4085808b067a0104033818f05f2098434e887104cd019e79780538102063a020c10b06920cf41d4801d00720104797907d0102069411482452c92087a020c10305f208a434f8244803b03cc0858533092e14d401c802d003a25dc07d8041060e0e3474180532d264c7c0719353249606640008067066a4c245b182db20e61b6c84c4067860e042ca3e8e2f00b759847d44053860e0e34741810b0de20fbc0df814f28fa1e0a020d5a10d6a4c7c38888a10e0a1a2200ec535003a537c35a401d8a6614d400e94df2d2603ec1c683eb060e05f498f816e803b14cc29a80532d2601040cf8199003a057c07d405380b603ea020c53301f6057cba390068073042c0d1819d034e00e402085350a66019c00e8053014e4c9cb49931f01c60fac0b7848d0776054a0b7c5770cce4fe42d6867882a70b5407d40e3821625dc07d9353200d029e085833f113a434421d80a7075a0fac26540a7aa3e03ea033c0410a6a00e4016810b00a61ad402b806723fe3f4a033c1172159015e02b82f90fd5014e02080390216014ca6f897680a701041d48533007200b408580532ba647fc94a405382160fcc246840d01f5010601c81a7005a042c10d808b053201041d48531092e056c085833d0116086c02982f9048208ec1228365043d014e1a4833d04c208fc04382670d3a0ed4206907d20f212341e0931e808300e4045810b04360cf41d4834902a60fcc246840d01a100e6085805300720d240534039821614c41a48039067a054a01cc10b069213c412681a7033a068c37b90232002002c09883450082038c36285050d8641cc03381f902de41ec3aa875924da1e149a7905f04f2412c01c87b481c70264049810b01c60dac02f827907e619941a882be801700b40054153834e0142053c1a7034640040ce90230262014c085833d092e029c29b84c9049a0db483982db02a641e4143904b0c56306c83e4153879241c4993907d0c56412c6a793cb041a1a7410a40a7800213e480880530216069c1a4907280a706740298533075214d404c8093034e068c0a980a6838f0e0416d9094814f4a54053810b092e199c3a2853f0d6a07ccb08887f039a1b2c0e3800106220754330864683ab1ad433f96af01ca07520f9c66702e2215c40c92b50b92172c33c8660814f042c06c80a701ae)))) (q (q (ReplayFast.packedGroup 6 0x2940c1853101ee07ec0a2808700ee0aac09081de801b00640088021006e011c00c800d124a05641d1809b011a4d62006c0d30032011c0289423060e060c01b8011011e026c02d81a30c62017c1d6800d0571017e183833b0225014601b80d301fe014202dc03717f20cfc1f58d5129361a22023d6410033060c00c853300b6011c033840700be023c04d803b010a4faa02fc0190a66034a02dc39100cd011e00c853300ce011c00c85310306017c037806b00b501be02f80190a66043c0238531030601bc035d25b02d64cc4221405f803214cc08780470a62060c02f806b00df245c148836b1a9e14140b5406ba4b605aca34829480bf0064299804700b6496c0b585ff0d064fd42e585c90cf200ec073806b00dd016e299853103060dac282816b28d204d2023c0190a6214cc008818300b6019c1c88713008e01f42e4805f061a01946b193aa80fb18fc7df820480b7006429885330022060c1c9804700ce016c9bc925b00c9016e203871323820c32023d389035100660c18019008e06c41c8805b2ac2019a03dc3e1079e090c7ad4047830605cc023809b01a5011e0c180190a26011c03d803701a6023c01d937d26f101ee02380678e32070c0694047830605ca00cc1830032217c01bc39300b900660c1925b00320dac1c8826d06ea0044a4a871880331b149318019068600da00cc18303c6558498981ab00ce0062008c9310022034c0e180470d6a51bc38c40478386060c298871928de00ec1c893790362171c123401181f6034c03e8393072200441c680fb03861ad416c85c70a621a1c08183a1008e077c8f485cd061e103492d807a80fb01f407d80d303861ad41839693030602cc39a836b03b2091c92d817d009302b402440b384162c642fe868880fb03ec07e925b01a6060c29894ef0a92144c36286c3097e590403e81590d5e03a427380b31a0a011a03ec1c325fa577c079807d01ff026c04640fd81f6060c48d836b0d861b1429880fd29de152407f80d302060c1c07492fb02270bec1d04103abbe063434440ff83f248fa07ec1830a62217c0d840fba97203f41c680fb0d6903f607e853326cd03f62998183038903ee2bc94e881f31b2c140800081e7452489683c922650306181830504d1018606995a3018201840a580f2818300cc030840f074e1cea042c3af05710186207959900c20214060406180c2034a060c17b01f24fac1c8960503b218bc069817b0066091c06040f98282034a079c061028103ae04d80ea818b0dc406240d3800e039a042c0850b82034a05dc0bb1ef9038e0718f44809301248b3402f805e57bc3da40e58c820b3c30b8672800b00148ad8f5d07b2453a002c0e5000a0f348b740e59ed60f1c7bb40e3a2160f3488740bb8176458206ecf2107a6420a06bc3e71e550346343820f02d5029e1d883ad270a0b849e0855c811302240538f2107ca3ca2053c3c3014d02ee1e683e722e5029e84483e7014d02d65a78b51141e23b459840af8fd61ad41298b5106b6046c5a740ad815a0f141e98f68815b3dd41f3915880cb01948ba8f7f079a458a051cba7174a2e545518b15044a2de204ed53b067e5a4c31f408b8bda17cc8af403da0a25c4401e8f5c80cb01948aa83d31ec901961f380648113029c7924087a12642ec0028f3280cf019c2998183071a062c0d8408183d203fa033c33d03060e34033925b10be0dac28281b080cf51bc194871900ce060c2c281db0ace15242a585170a1e1b14361853111fa07dc0dd966b0d122c640fb8061284619e42e5863f23be4d2c199849b046e02c431983ad116604e40e4875d238e0614018928f01dd019e0c19423071a51bc1948307200e3a0c18e87190d8606ec05783330882088a02dc5490a96016a02fc3070e3218fc1f183892d91014e029805f21120f1484c405f87ca0f44841405ba5e2143202ac8e100aa05d4099895f025d01561c68307035223dc04d83ad0571014e84a90850792429a024cf83079a45e2016c0f90c8613dc279903a804f0c6480c4025a0e641d41e98f1e8037006c0128fef079e3faa012c3b907ae3f9a00dcfed1fd20f447fa400b80021b6436e86db2165001e00383fd000e0e6c005801b01de1024a3f83f88037042c19e8007021e3ac429e81db0102064c7ec81788017001c08782b7073600b416482cb05d604943b4800b145a355c758805280170bac003810f2396517412e810f02160cf48fe8264800f0094016810b067a001c1d4805f00360ba40058139004e08e409f82a701a2042c8e78393039606cc04c8858804f001c158400b805a0094003810b00be0ba4158810b075209a411c821101ba0c84133801707e619948e7839306924a5c7e2400782160ea4068800702160d24016833d004a072c00591cf072608c49ac80270cc601241d8829f2792524c0f682d12cb50126085882925d658da005c00702160cf41d4802d01160a640ad819300160be410f824106ca0912005c08b000e0a640ad83a9017608fa003c10b069200b419e8049001609a41538261293e57a41d2875d238e39cc003400b8092042c1a4802d067a02d402a800b05c61bdc186875080ab0bdc085833d004a473c965815502f2009e14c80270f8501260858349005a0ea40128239046609cc17b82f907fe28b410f968b0532005c15d8829239e0154013c3f30cca) (q (ReplayFast.packedGroup 6 0x26c0ce81a707ca0f14331865f0cce02e4aa59099011a021c03e832f1f7e027403f837b03a6462200bc3e71e45003e0078f2b07a642a2007d09b001e035c854400f806a0144845800f0102468c1f09194801f422cb8b9269001e005a028c0351ec63e3402386230bf234246fd971724d2496c1a18097001e3d2c7898443012203dc2478f7b00a23c24088867f26c602847ca824d1bd900d60628f63006a3e1c1dc8f7a806b02cc04894691e76179c2838f190a0a431428080971a1218d46fd84931e12496c01a8f4b020e018c3bf926d040e0c543698f9726820d52059c06909ba02cc7cb40c5878642a2059cd631b5d01a69328069089d0206043808d018a4994034c5c903e1010680b83d12035001e0038f73078645da01cc03900820f9c1e9915680b7128c03440138026016a030c68101a1016e096805b00d604bc0528495008e02cc03081df0cfe0204072909707a64292072c10b1eee3e1c7c48f6d0c82185425182170f9e205407286731e8e0b24a4140818102011c0308f2507b24252040c04700c20f841e78f2280b7020402d801880c3018404b81a081d3021c36340a9834205aa03dc1a100a500ee8bb919b07924592002c00500f6001401d8f5f078a3db202ac9c106a5013e9a582cd009e06ca01dc00507a60f9c8a84027812e021c01840238636009a00dc0d9015203ca00bc5f901d1004e011809b00ba005c0478031012e499400d80130ce21e1c07f803b00aa03f42ed82a280ab023c018809724ca006c00b80130ce201543c380ff0136017405c80f080ab006c00986710136017400b834d011e00c404b92650aa6025403f80530c1a015406780bd058a1b3c470969b272640dc099838f2a8d015600986710136017400b834d05be00c404b807f011e033c05e80550155006e00986710136017400b834d00620254047801b2696249c1ca80ab85be025c1b0403b81560f3c01d40aba24e0f1c8974019803202aa078c3df16a1006e0478031012e499400d80aba10e425c1e290a4803700c404b808f24ca0062009c031012e01ac00d867f011e499400990b48037023c018809724ca043c018809700360254047926500a6110c0c8809b00ba474c0de401b802e03c405e8675011e00c404b926500d619f404d805d002e0d3400d85550aa6042c4af81fb039603cc21e80ab29561834111872502060c2c1be807f23520bfc88b40f1811e00c404b926500d619f400b85550136017499b9275278202f44af81cb01e61834392810306fa44d48d483d12301005e018801701e201aa087c10f0226463c1eb917282270ee41e8917c821f46948c183cf232d03c6340922e802f00c4047809724ca025400b80f082071b2c89a83b9079e182207fc0ff22b645441e8916881ff03fc8b783c9231503fe1e283e522f503f613182710311000e74b8002815702ac001407180e2000a07dc12b000503de109800281eb1e6400140f3a62a000a078c149000503be0f1800281d70de400140e986fe000a073c3770005037e46c80028047008c00140d3845e000a068c4e10005032e3b18002818b56ec00140c1a9ae000a05fd0ef000502e6967800281674bbc00140978b2e000a048c52f0005023629a8002810f14cc00140858e22000a037c717000501ae2dc800280cf16dc00140618b66000a028c5b1000501362bc8002808f15dc001403b84864492018d5250005006600c9095078e421200cc3cf0486420a009c0132155005e00181d7002e42541dc9098802f0f3c1eb90a680270f3c84e400d801a004c7c083e51f21004e1fa83e7233500368b68f6707864592003c3d107b63e02001c00d008e000c0ed80070f22039a001c00d000606141818151008e001c07380170ed2392c13a80311a0e4a3c0ee80ef01b6004a00bc047002e1d7c8e5874123fa51b405881610c920f8c00c82c3284e0a6c00380e7000622da00cc2af02f1004eb34812d081202fa006c01328de00640ed81610006001c1b7801301ce00ec0778407009a06140c9817923fa20d441d8391238e1f6420d80310f4200340b2827505ce246c58b818f046e0a9449395788033001c00980e7007603bc0268511031e0b9c0bc40138032004a026c0192e36004a00cc00701ce000c20a804d00c201440ed8573030a22ac00c816101b6058c0e7406180c2105400380e7008e05e41798169031d01860a3817880bf1a24096812f092a034202dc6230cd500660018185009a076c00380e71d1a00c43ae91c7251e03bc3af87ad008e006402683d502ce105a023c04700b6001c073801300be073c06d966905b9017e023800701ce013400983d500061da48e3875f0f56017cabc80b105fa0c4c062874103b5017e05c804780b6001c073804d00260f54023805f01d6105c3d5812d238e04a202fc00706de4d6202dc0030309014606583bd025d0136003811c808f000c060404580664d2a001c0610626000c00380e71a8e566c4858067012a0084019c04506ad000e00380e700c200cc07a8003062607943e9818701e202441af4033800e0dbc073803303b617c40aa40338382001c073836f0065000e00380e71252000a019c1410d2e0552001c00701ce00cc001806101bd00661828061060100461458293009a55b2006c0192a12003400c80d3025a04bc0088021009607fa010c04928a6025a008c12f025a) (ReplayFast.packedGroup 6 0x72c31f81590726473cab281b10e8a092c008400f81b6004c0168017039a56dc039800f081a497a00bc01301c10036020908c8013004c0038005092a012c0ef934b01be01ac33f800d0186002408292eb006a207494f946100290026003800d004e077c035867f0026001424a804b2696037c2fc83470012003c00b86250d25005e0138013068e001c002804b03be4d2c06f849500d619fc2fc800d001e0024061863f0d2604f40d881b300f207ea007c2df028607343129463057d0036013800703be01ac33f806f00260014025934b01be17e41a396f1291e036400f800d0c7e0eac16f9565027a557a006c6250c76065a004cf11023e045c1e78f0e800f009c0098347000e004cb789264800f009c9e7971727f100060008007001a0214004400d8002001c046804700a20022000c0872022000499381a703460234a34833f000e015405c8087068e02340194001800e00040078087034e02e424b819d00a61a0424d803f1fae0dac006400f810e023416b8191256a014c046808703224ad436580c1033a069c1a386811fb6188407681050936026404980d30e8a006a000c0872022001c0d380b9001e06740438497007a0002007c087011a064495a8108801b015c0004007800e069c05c80950136023c0d1819d001a02340438519008e23f468e800f010a005c4199051003a1ad403f802906f6008c64f8c27185230940d78ecb1d9e15c40ab94cc803b02540d1819d034e023419f91d301ea156c244969b12bd005e0d18d1d010e068404a809b011e06740d3800d011a048c05e82c5002e1b3cb4d81b70ab6131c1d680fb014e02dca1d833f013a1c94365860b06fa00ea00bc1230162026c0d3800d011a021c35a807f06f6010c05a913904c6136a007cd1d001a023404380cb01d6154c0e882c510ae5a6c36586b500fe0dec0e9919c800f0234003808503a20452003c087034204bc064808d010e003c022844303220074003400f802e04b409780a5001a021c032816b003a00e431086cb1fb603a41a280c102d209342ec868b0cf2520c02486810176038c2ea800e803b021c0d0800d011a005c00e806522ea3dfc02283db033500760468087034204b409780c9003a033447e800d0dae0dec0109469008a0164017402182d6008411a867f0d020e640fe802a803b024402f4009802e01340468087004a0004365800301820074041851912e627cc4f289d513d6256c2c982db06720022012c063010e020c02b800300b6007401289e50dae0b6c84f4063810e0204b8b808880b7021c041804d011a015c1c68033803a203200bc08d010e015435a9693089e4d4c00b8399071a0cbc003837d076a00cc8534017810e023402a969326a6113c00b800d025e182c0b58235009200e419785f70cfe1a0412686b1017600ac007868b04f6038c1a5866d0bd6421200bc0550172021c24b808d2d26113c35a94050d321464023801d13e6256c4f289eb0dda15cc8ec81b505b6055c84a860b002d015e07c81c7089501560468047010a01460e88066809b03bc1a3404189821a3c9cc403380660f4c1e190988047008cb96403d925a40c201ac075020100be0178035225e0f0c898403587b60f4c89b4007800e466c7c883d3230d00ce79483d11e4500be7aa8f5307a23d5a015c00f02d6414401e80bb03de022c156861300564dcc345868d1026019439385f704121aca00bc0dd078a005a006c087011a00d4028804d001a011402a80b9005e067404d83950df600040e980330cfe424a019c37d070a40d4892912922020bb41a784f900b500be0438063001b0134028808d010e003404781a301360254017946923a6145495a8d1d067e1724366807f26ca1c9468e80b906b6074c020901c805f021c03d400d810e023401a8051009a015c096810b0d960034a3480332a2a1a0c0079487292241941be800721fa44440178f90801b1b2c0b5800d276a3d0c1be404d80a20234026807101360a54a34806880e30134028808d010e01c403b8033088501c60268051010e01c4097812d032202a42ff81332a461a0a038c5cb0b92013402880870302014c2ff86830cf20644063404d80a202e401a808d010e011404b81a3033a026c03e85f72a7617ec02680a100e2500c7ed81d881431fac80a90e92256098c18c8b30809b01340428d20812f021c031c055011a0114031407780ee06740d6805280ef021c097812d02d64ed403b924b0c5a04cc1b54063806a0372028c1a7025e0234064805100c6024603781fe80bf01bc0104051811a0144a34806280a3017c0d3812f092a021c048805500a102460d38069810e02a202fc1a7025e032406781a51a3a04b4046808700c64d2c02c807f00d20e4c02f8683010a4fd401480af193d01a61ce89e9051d01660d3812f01920234221860b2696033c0d2819f010e0e641c686cd00d201640e9837d05e6255202cc10b000e411480e91b31f22016487e4063834e00d404381a101b900d604383c507ce068401a81a71e4500d6219803501e6121424d80c9017a0a8c40c94252e66021c0d083e7078a3c8c058808d010e023c0d1819d0136048c4af80bf026e5a6c42b83af076e0efc10c807f083652bc26d80b5014606bc100811507ba309c6148c2d03722b0a01ac087034200d4219816b00a31a0405640358346347404381a1012a))) (q (ReplayFast.packedGroup 3 0x240008005013d0026000802729a64d8c005400780020062002c00101ce01ac001804f0d0249da001c001000e027c002803f00064d2c00380188007037c0098005007e009ca7b80090d960644310800d0006072c01b863f032a024cb08874500260eaa004c0df000a00fc0038027002601ac03785d70cfe53dc0fa80131fae00c405581cb05be01b4349874501a900160038013004e00140ef804b0bf24d2c06f85d70012003c008802d1b9207aa008c6cb0c4200340e5863f02b20e4c8e7801503621d141b18010801f001c0ef806b0cfe00240098027000a12542eb804b2696037c2fc834701b6003c3658621001a) (q (ReplayFast.packedGroup 1 0x9c9da80010026000c40d9265089e4f3c2e98fa90d2500160048005004e0c8a002c001013e00140138001021a001a004c001004e002408680070013) (ReplayFast.packedGroup 0 0x28001000601ac003800900c2077a004c05d0512027a003c0272022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37246 : (runProg 6 (evenMask 217) (s37246,get4 s37246 0) p37246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h76 h80 h88 h100 h102 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R (R Z7191 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z894,Z5066,Z894,Z894⟩,⟨(R u29 Z1564 29),(R Z5559 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R (R Z6338 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z160,(R Z4222 u103 103),(R (R (R Z7443 u16 16) u64 64) u80 80),Z160⟩,⟨Z1025,Z5185,Z1025,Z1025⟩,⟨Z1840,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1840,Z1840⟩,⟨(R u120 Z2877 120),Z6536,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4546,Z7578,(R Z348 u103 103)⟩,⟨(R (R u24 Z1227 24) u56 56),Z5296,(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2217,(R Z6000 u104 104),Z2217,Z2217⟩,⟨Z3183,Z6696,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z547 76),(R Z4791 u103 103),Z7780,(R u76 Z547 76)⟩,⟨(R u60 Z1426 60),Z5425,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2362 109),Z6162,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,(R Z6861 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7293 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z934,Z5091,Z934,Z934⟩,⟨(R (R Z1656 u80 80) u88 88),Z5596,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z6376,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R (R Z7459 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z5210,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5761 u100 100) u103 103),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2965,(R Z6570 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4646 u63 63) u103 103) u127 127),Z7630,(R Z375 u16 16)⟩,⟨Z1329,(R (R Z5326 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2247,(R (R Z6042 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3321,(R (R Z6783 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z605 76),Z4815,(R (R Z7817 u64 64) u104 104),(R u76 Z605 76)⟩,⟨(R u29 Z1471 29),(R Z5454 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2446,Z6216,Z2446,Z2446⟩,⟨Z3579,(R (R Z6933 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R Z7382 u64 64),(R u65 Z63 65)⟩,⟨Z981,(R Z5119 u103 103),Z981,Z981⟩,⟨(R u102 Z1757 102),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4414,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u102 Z282 102)⟩,⟨(R Z1144 u88 88),(R (R Z5234 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5830 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3025 u63 63),(R Z6606 u104 104),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4730 u63 63) u127 127),Z7715,(R Z483 u12 12)⟩,⟨Z1358,(R Z5353 u100 100),Z1358,Z1358⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨Z671,(R Z4841 u103 103),Z671,Z671⟩,⟨(R u93 Z1494 93),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),Z6270,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3644,(R (R Z7068 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4046 u63 63) u127 127),(R (R Z7413 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z999,Z5146,Z999,Z999⟩,⟨Z1823,(R Z5670 u100 100),Z1823,Z1823⟩,⟨(R u120 Z2773 120),Z6496,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z310,(R (R Z4467 u63 63) u127 127),(R Z7521 u64 64),Z310⟩,⟨(R Z1198 u88 88),Z5261,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,Z5960,Z2178,Z2178⟩,⟨(R u60 Z3067 60),Z6640,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z505,Z4770,(R Z7744 u104 104),Z505⟩,⟨Z1396,(R Z5391 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z6120,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z6842,Z3454,Z3454⟩⟩,⟨⟨Z767,(R Z4878 u103 103),Z767,Z767⟩,⟨(R u29 Z1510 29),(R Z5524 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2523 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3719,Z7093,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3797,(R (R Z7196 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z908,(R (R Z5072 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 Z1581 93),Z5566,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,(R (R Z6344 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z165 u12 12),Z4247,(R (R Z7447 u16 16) u80 80),(R Z165 u12 12)⟩,⟨Z1035,Z5194,Z1035,Z1035⟩,⟨(R u109 (R u102 Z1906 102) 109),(R Z5730 u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6544,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4557 u100 100) u103 103),(R Z7587 u64 64),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),Z5305,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,Z6012,Z2225,Z2225⟩,⟨Z3206,Z6726,Z3206,Z3206⟩⟩,⟨⟨Z554,(R (R Z4798 u63 63) u127 127),Z7794,Z554⟩,⟨Z1440,(R Z5433 u100 100),Z1440,Z1440⟩,⟨Z2382,Z6178,Z2382,Z2382⟩,⟨Z3545,Z6865,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3857,(R (R Z7300 u16 16) u80 80),Z35⟩,⟨Z958,Z5096,Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5602,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),Z6384,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4361,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z227 65)⟩,⟨Z1105,Z5215,Z1105,Z1105⟩,⟨Z1996,(R Z5768 u100 100),Z1996,Z1996⟩,⟨Z2989,Z6578,Z2989,Z2989⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4666,Z7693,(R (R Z402 u88 88) u104 104)⟩,⟨Z1341,(R Z5332 u103 103),Z1341,Z1341⟩,⟨(R u60 Z2254 60),Z6050,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3331,(R (R Z6787 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4820,Z7821,(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1476 29),Z5459,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6236 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3613,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R (R Z7398 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z986,Z5125,Z986,Z986⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨Z2734,Z6424,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z286 102),Z4422,(R (R Z7484 u16 16) u80 80),(R u102 Z286 102)⟩,⟨Z1148,Z5240,Z1148,Z1148⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6616 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z491,Z4753,(R Z7722 u64 64),Z491⟩,⟨Z1368,Z5361,Z1368,Z1368⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,Z6812,Z3385,Z3385⟩⟩,⟨⟨Z696,(R (R Z4848 u63 63) u127 127),Z696,Z696⟩,⟨(R u93 Z1498 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2506 113),Z6284,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3656,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R (R Z7419 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1003,(R Z5155 u100 100),Z1003,Z1003⟩,⟨Z1827,Z5691,Z1827,Z1827⟩,⟨(R u102 Z2777 102),(R Z6504 u104 104),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z318,Z4491,Z7528,Z318⟩,⟨(R u24 Z1203 24),(R (R Z5267 u63 63) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2185,(R (R Z5971 u16 16) u80 80),Z2185,Z2185⟩,⟨(R (R u60 Z3075 60) u64 64),Z6658,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z525,(R Z4774 u100 100),Z7748,Z525⟩,⟨Z1409,Z5401,Z1409,Z1409⟩,⟨(R u45 Z2330 45),Z6134,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R Z6847 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z773 u80 80),Z4887,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5532 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2527 49),(R (R Z6315 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3737,Z7138,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,Z7206,(R u65 Z20 65)⟩,⟨Z923,(R Z5078 u100 100),Z923,Z923⟩,⟨(R u93 Z1593 93),Z5575,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z173,Z4262,(R (R Z7451 u16 16) u80 80),Z173⟩,⟨Z1039,(R Z5198 u100 100),Z1039,Z1039⟩,⟨(R u102 Z1967 102),Z5736,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2928 113),Z6554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,(R Z4582 u100 100),Z7599,Z357⟩,⟨(R u93 Z1299 93),Z5314,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2238,Z6020,Z2238,Z2238⟩,⟨(R u120 Z3304 120),Z6741,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z558,Z4802,(R Z7800 u104 104),Z558⟩,⟨(R u76 Z1445 76),Z5441,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2393 45),Z6192,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3563,Z6872,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z967,Z5104,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5609 u100 100) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z6392,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R (R Z4366 u63 63) u127 127),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z247⟩,⟨Z1114,(R (R Z5221 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2037,(R (R (R Z5778 u63 63) u100 100) u127 127),Z2037,Z2037⟩,⟨(R Z2993 u124 124),Z6588,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4674,Z7699,(R u1 Z408 1)⟩,⟨Z1348,Z5341,Z1348,Z1348⟩,⟨(R u76 Z2272 76),Z6062,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3339,(R (R Z6791 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4826,(R Z7832 u64 64),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1486 93),(R Z5466 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u104 104),Z6254,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3619,(R (R Z6943 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4001,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z71 65)⟩,⟨Z991,Z5133,Z991,Z991⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5646 u63 63) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2760 u38 38) u56 56),Z6434,(R (R Z2760 u38 38) u56 56),(R (R Z2760 u38 38) u56 56)⟩⟩,⟨⟨Z290,(R Z4439 u103 103),Z7490,Z290⟩,⟨(R u24 Z1158 24),(R (R Z5246 u63 63) u127 127),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2156,(R (R Z5852 u63 63) u127 127),Z2156,Z2156⟩,⟨(R Z3051 u127 127),(R Z6620 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4757,Z7734,(R u76 Z497 76)⟩,⟨Z1382,Z5367,Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z6102,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,Z6829,Z3417,Z3417⟩⟩,⟨⟨(R Z720 u80 80),Z4854,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z5501,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2510 113),(R (R Z6295 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3690,(R (R Z7078 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4187 u63 63) u127 127),(R (R Z7434 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u24 Z1007 24),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1831,Z5700,Z1831,Z1831⟩,⟨Z2787,Z6516,Z2787,Z2787⟩⟩,⟨⟨Z328,(R (R Z4512 u63 63) u127 127),Z7536,Z328⟩,⟨(R u24 Z1209 24),(R Z5275 u100 100),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6666,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z537 u12 12),Z4782,(R Z7770 u104 104),(R Z537 u12 12)⟩,⟨Z1413,Z5410,Z1413,Z1413⟩,⟨(R u45 Z2336 45),Z6142,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,Z6853,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4897 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5537,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2531 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3758,(R Z7150 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R Z7269 u104 104),(R u65 Z25 65)⟩,⟨Z930,Z5086,Z930,Z930⟩,⟨Z1645,(R (R Z5586 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u49 Z2589 49),Z6364,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z181 76),Z4316,(R (R Z7455 u16 16) u80 80),(R u76 Z181 76)⟩,⟨(R u93 Z1070 93),Z5203,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5742 u63 63) u127 127),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2946,Z6562,Z2946,Z2946⟩⟩,⟨⟨(R u24 Z365 24),(R Z4621 u103 103),(R Z7617 u64 64),(R u24 Z365 24)⟩,⟨Z1321,(R Z5319 u103 103),Z1321,Z1321⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R (R Z3313 u124 124) u127 127),Z6774,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4811,(R Z7805 u104 104),(R u76 Z595 76)⟩,⟨(R u76 Z1453 76),Z5448,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2412 109),Z6200,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3570,(R (R Z6886 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7356,(R u1 Z43 1)⟩,⟨Z971,Z5109,Z971,Z971⟩,⟨Z1736,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1736,Z1736⟩,⟨(R Z2651 u56 56),Z6408,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z275,Z4378,(R (R Z7472 u16 16) u80 80),Z275⟩,⟨Z1139,(R Z5227 u103 103),Z1139,Z1139⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2997,(R Z6598 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z459,Z4702,(R Z7709 u104 104),Z459⟩,⟨Z1354,Z5347,Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R Z6070 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,Z6800,Z3355,Z3355⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4831,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5481 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6262 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3635,(R Z6951 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R (R Z7408 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z995 24),(R Z5140 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1819,Z5656,Z1819,Z1819⟩,⟨(R u102 Z2768 102),Z6442,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z294,Z4450,Z7498,Z294⟩,⟨Z1193,Z5256,Z1193,Z1193⟩,⟨Z2162,(R (R Z5868 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u60 Z3060 60),Z6630,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4766,(R Z7740 u64 64),(R u76 Z501 76)⟩,⟨Z1388,(R (R Z5374 u100 100) u103 103),Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3428,(R Z6838 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z746 u16 16),(R Z4861 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1506 29),Z5516,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3710,Z7086,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4203,(R (R Z7438 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1018,(R (R Z5177 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1835,(R Z5710 u100 100),Z1835,Z1835⟩,⟨(R (R Z2839 u103 103) u127 127),Z6524,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z334,Z4529,Z7552,Z334⟩,⟨(R u24 Z1218 24),(R Z5290 u103 103),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨(R Z3179 u64 64),Z6680,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4786,(R (R Z7775 u64 64) u104 104),(R u76 Z543 76)⟩,⟨Z1418,Z5420,Z1418,Z1418⟩,⟨(R u109 Z2358 109),Z6152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,(R Z6857 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5060,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R Z5544 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2551 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3762,Z7170,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R (R Z7192 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z904,Z5067,Z904,Z904⟩,⟨(R u29 Z1565 29),(R Z5560 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z162 u12 12),Z4227,(R (R Z7444 u16 16) u80 80),(R Z162 u12 12)⟩,⟨Z1029,(R (R Z5186 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1844,(R Z5725 u103 103),Z1844,Z1844⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6538 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4547,Z7581,(R Z349 u103 103)⟩,⟨Z1254,(R (R Z5297 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2220,Z6004,Z2220,Z2220⟩,⟨Z3195,(R Z6698 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z548 76),Z4792,Z7783,(R u76 Z548 76)⟩,⟨(R u60 Z1428 60),Z5426,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6164,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3503,(R (R Z6862 u64 64) u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R (R Z7296 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z936,(R Z5092 u100 100),Z936,Z936⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5597 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6378,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4330 u100 100),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z207 1)⟩,⟨Z1095,Z5211,Z1095,Z1095⟩,⟨Z1983,(R (R Z5762 u100 100) u103 103),Z1983,Z1983⟩,⟨Z2978,(R Z6572 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z380,(R (R (R Z4647 u63 63) u103 103) u127 127),(R Z7631 u64 64),Z380⟩,⟨Z1330,Z5328,Z1330,Z1330⟩,⟨(R u60 Z2248 60),(R (R Z6044 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R (R Z6784 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z606 76),(R Z4816 u100 100),Z7818,(R u76 Z606 76)⟩,⟨(R u29 Z1472 29),(R Z5456 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2456 u64 64),Z6218,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3585,(R (R Z6935 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,Z7383,(R u65 Z64 65)⟩,⟨Z983,Z5120,Z983,Z983⟩,⟨(R Z1762 u100 100),Z5632,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2708 113),(R Z6418 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4418 u63 63) u127 127),(R (R Z7480 u16 16) u80 80),(R u102 Z283 102)⟩,⟨(R Z1145 u88 88),Z5236,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3041,(R Z6608 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4731 u63 63) u127 127),Z7716,(R u76 Z486 76)⟩,⟨Z1359,(R Z5355 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2307 45),Z6086,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3375,Z6808,Z3375,Z3375⟩⟩,⟨⟨(R Z692 u16 16),Z4842,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),Z5488,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6272,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3645,(R (R Z7069 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4047 u63 63) u127 127),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨(R u24 Z1000 24),(R (R Z5147 u63 63) u127 127),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1824,Z1824⟩,⟨(R u120 (R u102 Z2774 102) 120),Z6498,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨Z314,Z4469,Z7522,Z314⟩,⟨(R Z1199 u88 88),Z5262,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2182,Z5964,Z2182,Z2182⟩,⟨(R u60 Z3068 60),Z6644,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z510,Z4771,(R Z7745 u104 104),Z510⟩,⟨Z1406,(R (R (R Z5396 u63 63) u103 103) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z6126,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,Z6843,Z3456,Z3456⟩⟩,⟨⟨Z768,(R Z4881 u103 103),Z768,Z768⟩,⟨(R u93 Z1527 93),Z5525,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3722,(R Z7120 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R (R Z7199 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z920,Z5073,Z920,Z920⟩,⟨(R u93 Z1582 93),Z5567,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4250 u63 63) u127 127),(R (R Z7448 u16 16) u80 80),(R Z166 u12 12)⟩,⟨(R Z1036 u88 88),Z5195,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2893,Z6546,Z2893,Z2893⟩⟩,⟨⟨Z353,(R (R Z4558 u100 100) u103 103),(R Z7589 u104 104),Z353⟩,⟨(R u93 Z1287 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,Z6014,Z2235,Z2235⟩,⟨Z3207,(R (R Z6733 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z555,Z4799,(R Z7797 u104 104),Z555⟩,⟨Z1441,(R Z5435 u103 103),Z1441,Z1441⟩,⟨(R u45 Z2383 45),Z6180,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3546,(R Z6868 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R (R Z7301 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z959,Z5100,Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5603,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4362,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1107 24),Z5216,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1999,(R Z5772 u100 100),Z1999,Z1999⟩,⟨Z2990,Z6580,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4667,Z7694,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1344,Z5334,Z1344,Z1344⟩,⟨(R u60 Z2256 60),Z6052,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3333,(R (R Z6788 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4821,(R Z7826 u64 64),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1483 29),Z5462,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6238,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3614,(R (R Z6939 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R (R Z7400 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z988,(R (R Z5126 u63 63) u127 127),Z988,Z988⟩,⟨Z1789,Z5641,Z1789,Z1789⟩,⟨(R Z2756 u56 56),Z6426,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z287,Z4426,(R (R Z7486 u16 16) u80 80),Z287⟩,⟨(R u24 Z1149 24),Z5241,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2150,(R (R Z5842 u63 63) u127 127),Z2150,Z2150⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6617 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z492,Z4754,Z7730,Z492⟩,⟨Z1369,(R (R Z5362 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6094,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,Z6813,Z3395,Z3395⟩⟩,⟨⟨Z714,(R Z4849 u100 100),Z714,Z714⟩,⟨(R u93 Z1499 93),Z5494,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2507 113),Z6286,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3680,(R (R Z7075 u16 16) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4146,(R (R Z7420 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1004,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1004,Z1004⟩,⟨Z1828,(R (R Z5692 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2778,Z6508,Z2778,Z2778⟩⟩,⟨⟨Z320,Z4507,Z7532,Z320⟩,⟨(R u24 Z1204 24),(R (R Z5269 u100 100) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2186,Z5974,Z2186,Z2186⟩,⟨(R (R u60 Z3078 60) u64 64),Z6660,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z531,(R Z4776 u103 103),Z7751,Z531⟩,⟨Z1410,(R (R Z5402 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2332 45),Z6136,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,(R Z6848 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4888 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5534 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3739,Z7139,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R Z7240 u104 104),(R u65 Z21 65)⟩,⟨Z924,(R Z5080 u103 103),Z924,Z924⟩,⟨(R Z1604 u127 127),(R (R Z5576 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z175 76),Z4306,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u76 Z175 76)⟩,⟨(R Z1040 u88 88),(R Z5200 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1968 102),(R (R Z5737 u63 63) u127 127),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2933 113),Z6556,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4586 u63 63) u100 100) u127 127),Z7612,(R u24 Z359 24)⟩,⟨Z1304,Z5315,Z1304,Z1304⟩,⟨Z2239,Z6022,Z2239,Z2239⟩,⟨(R u120 Z3305 120),Z6743,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z564,(R Z4803 u100 100),(R Z7801 u104 104),Z564⟩,⟨(R u76 Z1447 76),(R (R Z5442 u63 63) u127 127),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2395 45),Z6194,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3564,(R Z6873 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7318,(R u1 Z40 1)⟩,⟨Z968,(R Z5105 u100 100),Z968,Z968⟩,⟨Z1712,(R Z5610 u100 100),Z1712,Z1712⟩,⟨Z2626,Z6394,Z2626,Z2626⟩⟩,⟨⟨Z261,(R (R Z4367 u63 63) u127 127),(R (R Z7468 u16 16) u80 80),Z261⟩,⟨Z1127,Z5223,Z1127,Z1127⟩,⟨Z2039,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2039,Z2039⟩,⟨(R Z2994 u124 124),Z6592,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4686,(R Z7704 u64 64),(R u65 Z434 65)⟩,⟨Z1349,(R Z5342 u100 100),Z1349,Z1349⟩,⟨(R u76 Z2275 76),Z6064,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3351,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4827,Z7840,(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1487 93),(R Z5467 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6256,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3620,(R (R Z6944 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,Z4005,(R (R Z7404 u16 16) u80 80),Z87⟩,⟨Z992,Z5136,Z992,Z992⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5652 u63 63) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2762 120),Z6436,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u102 Z291 102),Z4442,Z7494,(R u102 Z291 102)⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z2157,Z5855,Z2157,Z2157⟩,⟨(R u60 Z3054 60),(R Z6622 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4758 u100 100),Z7735,(R u76 Z498 76)⟩,⟨Z1383,Z5368,Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6106,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z6830,Z3422,Z3422⟩⟩,⟨⟨(R Z721 u80 80),Z4857,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3691,(R (R Z7079 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4195,(R (R Z7435 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u24 Z1008 24),Z5172,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1832,(R (R Z5701 u63 63) u127 127),Z1832,Z1832⟩,⟨(R Z2810 u56 56),Z6518,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z329,(R Z4521 u103 103),Z7546,Z329⟩,⟨(R u24 Z1212 24),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6668,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4783 u63 63) u127 127),(R Z7772 u104 104),(R u76 Z539 76)⟩,⟨Z1414,(R (R Z5411 u63 63) u127 127),Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z6144,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,Z6854,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4903 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),Z5540,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),(R (R Z6323 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3759,(R (R Z7151 u64 64) u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7270 u104 104),(R u65 Z26 65)⟩,⟨Z931,(R (R Z5087 u63 63) u127 127),Z931,Z931⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5590 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6366,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z184 76),Z4318,(R (R Z7456 u16 16) u80 80),(R u76 Z184 76)⟩,⟨(R u93 Z1076 93),Z5206,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5745,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u60 Z2958 60),Z6564,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z366,(R Z4627 u103 103),Z7618,Z366⟩,⟨Z1322,Z5321,Z1322,Z1322⟩,⟨Z2243,Z6034,Z2243,Z2243⟩,⟨Z3317,(R (R Z6779 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4812 u63 63) u127 127),(R Z7806 u104 104),(R u76 Z599 76)⟩,⟨(R u76 Z1456 76),Z5449,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2421 109),(R Z6202 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3572,Z6887,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z7362 u104 104),(R u1 Z44 1)⟩,⟨Z972,(R (R Z5114 u63 63) u127 127),Z972,Z972⟩,⟨(R Z1737 u38 38),(R Z5625 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2661 120),Z6410,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z276,(R Z4382 u100 100),(R (R (R Z7473 u16 16) u64 64) u80 80),Z276⟩,⟨Z1140,Z5228,Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R Z5823 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2998 u124 124),(R Z6600 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z466,Z4703,(R Z7710 u104 104),Z466⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R Z6072 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z6801,Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4836,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5482 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6264 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3639,Z6956,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R (R Z7409 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z996 24),Z5141,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨(R u102 Z2770 102),Z6444,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z300,Z4451,(R Z7500 u64 64),Z300⟩,⟨(R Z1195 u88 88),(R (R Z5257 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2164,Z5954,Z2164,Z2164⟩,⟨(R u60 Z3061 60),Z6632,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z502,(R (R Z4767 u63 63) u127 127),(R Z7741 u104 104),Z502⟩,⟨Z1391,(R Z5376 u100 100),Z1391,Z1391⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3430,Z6839,Z3430,Z3430⟩⟩,⟨⟨(R Z747 u16 16),(R Z4862 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3713,Z7088,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4209,(R (R Z7439 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1019,Z5178,Z1019,Z1019⟩,⟨Z1836,(R Z5711 u100 100),Z1836,Z1836⟩,⟨(R u120 Z2867 120),Z6528,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z340,Z4530,Z7554,Z340⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R (R Z5291 u63 63) u103 103) u127 127),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2210,Z5994,Z2210,Z2210⟩,⟨(R Z3180 u64 64),Z6690,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z544 76),Z4787,Z7776,(R u76 Z544 76)⟩,⟨(R u60 Z1420 60),(R Z5421 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2359 109),Z6154,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,(R Z6858 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5062,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5545 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3763,(R Z7171 u64 64),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u1 Z8 1)⟩,⟨Z906,Z5068,Z906,Z906⟩,⟨(R u29 Z1567 29),(R Z5561 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z163 u12 12),Z4235,(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z163 u12 12)⟩,⟨Z1030,(R (R Z5192 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1871,(R Z5726 u103 103),Z1871,Z1871⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6540 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4550 u63 63) u127 127),Z7582,(R Z350 u103 103)⟩,⟨(R u29 Z1255 29),Z5298,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨Z3202,Z6704,Z3202,Z3202⟩⟩,⟨⟨Z550,Z4794,Z7784,Z550⟩,⟨(R u60 Z1431 60),(R (R Z5430 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6166 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3505,Z6863,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3855,(R (R Z7298 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z941,(R Z5094 u103 103),Z941,Z941⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5600 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6380,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4338 u103 103),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z221 65)⟩,⟨(R u24 Z1098 24),(R Z5212 u100 100),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1984,(R (R Z5766 u100 100) u103 103),Z1984,Z1984⟩,⟨Z2979,Z6574,Z2979,Z2979⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4651,Z7688,(R (R Z400 u80 80) u88 88)⟩,⟨Z1333,Z5329,Z1333,Z1333⟩,⟨(R u60 Z2250 60),Z6046,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3327,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z607 76),(R Z4818 u103 103),Z7819,(R u76 Z607 76)⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z6220,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3589,(R (R Z6936 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,Z7386,(R u65 Z65 65)⟩,⟨Z984,Z5121,Z984,Z984⟩,⟨Z1765,Z5633,Z1765,Z1765⟩,⟨(R u113 Z2719 113),(R Z6420 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,(R (R Z4419 u63 63) u127 127),(R (R Z7481 u16 16) u80 80),Z284⟩,⟨Z1146,(R Z5237 u100 100),Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,(R Z6612 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z488 76),Z4751,Z7720,(R u76 Z488 76)⟩,⟨Z1360,Z5357,Z1360,Z1360⟩,⟨(R u45 Z2308 45),Z6088,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3382,(R Z6810 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z694 u16 16),Z4844,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z5489,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2502 49),Z6278,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3649,(R (R Z7071 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R (R Z7417 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u24 Z1001 24),(R (R Z5149 u100 100) u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,(R Z5681 u103 103),Z1825,Z1825⟩,⟨(R u120 Z2775 120),Z6500,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z315,Z4470,Z7524,Z315⟩,⟨Z1200,Z5263,Z1200,Z1200⟩,⟨Z2183,Z5968,Z2183,Z2183⟩,⟨(R u60 Z3072 60),Z6648,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z512,Z4772,(R Z7746 u104 104),Z512⟩,⟨Z1407,Z5397,Z1407,Z1407⟩,⟨(R u109 Z2328 109),Z6128,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z6845,Z3458,Z3458⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4882 u63 63) u103 103) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5526,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3733,Z7125,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R (R Z7200 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z921,Z5076,Z921,Z921⟩,⟨(R u93 Z1590 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z4251 u63 63) u127 127),(R (R Z7449 u16 16) u80 80),(R Z167 u12 12)⟩,⟨(R Z1037 u88 88),Z5196,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z1956 102),Z5732,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2895 49),Z6548,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,(R (R Z4560 u100 100) u103 103),Z7594,Z354⟩,⟨(R u93 Z1292 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2236,Z6016,Z2236,Z2236⟩,⟨Z3208,Z6737,Z3208,Z3208⟩⟩,⟨⟨Z556,Z4800,(R Z7798 u104 104),Z556⟩,⟨(R u76 Z1442 76),Z5437,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2384 45),Z6182,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3547,Z6869,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7304 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z960,(R (R Z5101 u63 63) u127 127),Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),Z6388,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4363,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z233 65)⟩,⟨(R u24 Z1108 24),Z5217,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2002,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2002,Z2002⟩,⟨Z2991,Z6584,Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4670 u63 63) u127 127),(R Z7696 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1346,Z5335,Z1346,Z1346⟩,⟨(R u60 Z2259 60),Z6058,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3335,(R (R Z6789 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4824,Z7830,(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6242,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3615,(R (R Z6940 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R (R Z7401 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z989,Z5127,Z989,Z989⟩,⟨Z1791,(R (R Z5642 u63 63) u127 127),Z1791,Z1791⟩,⟨(R (R Z2757 u38 38) u56 56),Z6428,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z288 102),Z4427,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u102 Z288 102)⟩,⟨(R u24 Z1154 24),Z5242,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2151,Z5845,Z2151,Z2151⟩,⟨(R Z3049 u124 124),(R Z6618 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z495,Z4755,(R Z7731 u64 64),Z495⟩,⟨Z1370,(R Z5363 u100 100),Z1370,Z1370⟩,⟨(R u109 Z2315 109),Z6096,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3412,Z6815,Z3412,Z3412⟩⟩,⟨⟨(R Z718 u80 80),(R Z4851 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,Z5497,Z1500,Z1500⟩,⟨(R u113 Z2508 113),Z6288,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3684,(R (R Z7076 u16 16) u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,(R (R Z7421 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1005,(R Z5165 u103 103),Z1005,Z1005⟩,⟨Z1829,Z5693,Z1829,Z1829⟩,⟨(R u102 Z2779 102),Z6510,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z321,(R (R Z4510 u63 63) u127 127),Z7533,Z321⟩,⟨(R u24 Z1206 24),(R Z5270 u100 100),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2187,Z5976,Z2187,Z2187⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6662,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z535 u12 12),Z4777,Z7757,(R Z535 u12 12)⟩,⟨Z1411,Z5403,Z1411,Z1411⟩,⟨(R u45 Z2333 45),(R Z6138 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z6849,Z3464,Z3464⟩⟩,⟨⟨Z776,(R (R Z4893 u63 63) u127 127),Z776,Z776⟩,⟨(R u93 Z1532 93),Z5535,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3741,(R Z7145 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,Z7254,(R u65 Z22 65)⟩,⟨Z926,Z5081,Z926,Z926⟩,⟨Z1606,Z5579,Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z6360,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4310 u63 63) u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u76 Z178 76)⟩,⟨(R Z1041 u88 88),Z5201,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z1969 102),Z5738,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2934 113),Z6558,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z360,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7615,Z360⟩,⟨Z1307,Z5316,Z1307,Z1307⟩,⟨Z2240,Z6024,Z2240,Z2240⟩,⟨Z3306,(R (R Z6749 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u76 Z593 76),Z4806,(R Z7803 u104 104),(R u76 Z593 76)⟩,⟨Z1450,Z5443,Z1450,Z1450⟩,⟨(R u45 Z2397 45),Z6196,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3566,Z6874,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7343,(R u1 Z41 1)⟩,⟨Z969,(R Z5107 u103 103),Z969,Z969⟩,⟨(R Z1734 u38 38),(R Z5611 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2628,Z6396,Z2628,Z2628⟩⟩,⟨⟨Z264,Z4370,(R (R Z7470 u16 16) u80 80),Z264⟩,⟨Z1128,Z5224,Z1128,Z1128⟩,⟨Z2048,(R (R (R Z5788 u63 63) u100 100) u127 127),Z2048,Z2048⟩,⟨(R Z2995 u124 124),Z6594,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4690 u63 63) u127 127),(R Z7705 u104 104),(R u65 Z447 65)⟩,⟨Z1351,Z5345,Z1351,Z1351⟩,⟨(R u76 Z2281 76),Z6066,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3352,Z6793,Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4828 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5471 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2484 u80 80),Z6258,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3632,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z4006,(R (R Z7405 u16 16) u80 80),Z88⟩,⟨Z993,(R (R Z5137 u63 63) u127 127),Z993,Z993⟩,⟨(R Z1815 u100 100),(R Z5653 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6438,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R u102 Z292 102),Z4446,Z7495,(R u102 Z292 102)⟩,⟨Z1187,Z5252,Z1187,Z1187⟩,⟨Z2158,(R (R Z5856 u63 63) u127 127),Z2158,Z2158⟩,⟨(R u60 Z3055 60),(R Z6623 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4760 u103 103),Z7738,(R u76 Z499 76)⟩,⟨Z1384,Z5371,Z1384,Z1384⟩,⟨(R u109 Z2319 109),Z6108,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,(R Z6831 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z722,(R (R Z4858 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1504 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3707,(R (R Z7080 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4198,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z126 65)⟩,⟨Z1009,Z5173,Z1009,Z1009⟩,⟨Z1833,(R (R Z5707 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u120 Z2817 120),Z6520,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z331,(R Z4522 u103 103),Z7549,Z331⟩,⟨(R u24 Z1213 24),(R Z5285 u103 103),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6670 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),Z4784,(R Z7773 u104 104),(R u76 Z541 76)⟩,⟨Z1415,(R (R Z5417 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u109 Z2356 109),Z6146,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,(R Z6855 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5057,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2549 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3760,Z7152,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,Z7281,(R u65 Z27 65)⟩,⟨Z932,Z5088,Z932,Z932⟩,⟨(R Z1654 u88 88),Z5591,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),Z6368,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u100 100),Z4319,(R (R Z7457 u16 16) u80 80),(R Z190 u100 100)⟩,⟨(R u93 Z1077 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5746 u63 63) u127 127),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u60 Z2959 60),(R Z6566 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4631 u103 103),Z7620,(R u24 Z369 24)⟩,⟨Z1323,Z5322,Z1323,Z1323⟩,⟨Z2244,Z6036,Z2244,Z2244⟩,⟨Z3319,(R (R Z6780 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z600 76),Z4813,(R Z7815 u104 104),(R u76 Z600 76)⟩,⟨(R Z1461 u124 124),Z5452,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6204 u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3575,(R (R Z6902 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z7370 u104 104),(R u1 Z45 1)⟩,⟨Z979,Z5116,Z979,Z979⟩,⟨(R u102 Z1755 102),(R Z5626 u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2667 120),Z6412,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4390 u103 103),(R (R Z7476 u16 16) u80 80),(R u102 Z277 102)⟩,⟨(R Z1142 u88 88),Z5229,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2096 45),(R Z5826 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2999,(R Z6602 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z477,(R (R Z4706 u63 63) u127 127),(R (R Z7711 u64 64) u104 104),Z477⟩,⟨Z1356,(R (R Z5351 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u45 Z2299 45),Z6074,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,Z6803,Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4837 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5483 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z6266,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3641,(R (R Z7015 u64 64) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z997,Z5142,Z997,Z997⟩,⟨Z1821,Z5661,Z1821,Z1821⟩,⟨(R u120 Z2771 120),(R Z6446 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z308,Z4462,Z7516,Z308⟩,⟨(R Z1196 u88 88),(R Z5258 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2176,Z5956,Z2176,Z2176⟩,⟨(R u60 Z3062 60),Z6636,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z503,Z4768,(R Z7742 u104 104),Z503⟩,⟨Z1394,(R Z5380 u100 100),Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R Z6840 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z748 u16 16),(R Z4866 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z5521,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R (R Z6307 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3715,Z7089,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4210,(R (R Z7441 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1023,Z5181,Z1023,Z1023⟩,⟨Z1837,(R Z5712 u100 100),Z1837,Z1837⟩,⟨(R u120 Z2868 120),(R Z6532 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z343,Z4531,Z7555,Z343⟩,⟨(R (R u24 Z1224 24) u56 56),Z5292,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2211,Z5996,Z2211,Z2211⟩,⟨(R Z3181 u64 64),Z6692,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4788,Z7778,(R u76 Z545 76)⟩,⟨(R u60 Z1422 60),(R Z5423 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6156,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3498,(R Z6859 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5063 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5549 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3764,Z7182,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R (R Z7195 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z907,Z5071,Z907,Z907⟩,⟨(R u93 Z1580 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z164,Z4246,(R (R Z7446 u16 16) u80 80),Z164⟩,⟨Z1031,Z5193,Z1031,Z1031⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5727 u103 103),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6542,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4551 u63 63) u127 127),Z7586,(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,Z6008,Z2224,Z2224⟩,⟨Z3205,(R (R Z6716 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z551,Z4797,Z7785,Z551⟩,⟨(R Z1434 u12 12),Z5432,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2365 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3506,Z6864,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3856,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z34 65)⟩,⟨Z957,Z5095,Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5601,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),Z6383,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4350,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z226 65)⟩,⟨(R u24 Z1099 24),(R Z5214 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1987,(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),Z1987,Z1987⟩,⟨Z2982,Z6576,Z2982,Z2982⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4655,(R Z7689 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1337,(R Z5330 u100 100),Z1337,Z1337⟩,⟨Z2253,Z6048,Z2253,Z2253⟩,⟨Z3328,(R (R Z6786 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z611 76),Z4819,Z7820,(R u76 Z611 76)⟩,⟨(R u29 Z1475 29),Z5458,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6224,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3591,(R (R Z6937 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,Z7395,(R u65 Z66 65)⟩,⟨Z985,Z5122,Z985,Z985⟩,⟨Z1770,(R (R Z5637 u63 63) u127 127),Z1770,Z1770⟩,⟨Z2731,Z6422,Z2731,Z2731⟩⟩,⟨⟨Z285,(R (R Z4420 u63 63) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),Z285⟩,⟨(R Z1147 u88 88),(R Z5239 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),Z5838,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6614 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4752,Z7721,(R u76 Z489 76)⟩,⟨Z1363,Z5358,Z1363,Z1363⟩,⟨(R u45 Z2312 45),Z6090,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3384,Z6811,Z3384,Z3384⟩⟩,⟨⟨(R Z695 u16 16),Z4847,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),Z5492,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,(R (R Z7073 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4130,(R (R Z7418 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u24 Z1002 24),(R Z5150 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1826,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1826,Z1826⟩,⟨(R u120 (R u102 Z2776 102) 120),(R Z6502 u104 104),(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨Z317,(R Z4476 u100 100),Z7525,Z317⟩,⟨(R u24 Z1202 24),Z5266,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2184,(R (R Z5970 u16 16) u80 80),Z2184,Z2184⟩,⟨(R (R u60 Z3073 60) u64 64),Z6656,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z524,Z4773,(R (R Z7747 u64 64) u104 104),Z524⟩,⟨Z1408,Z5398,Z1408,Z1408⟩,⟨Z2329,Z6130,Z2329,Z2329⟩,⟨Z3460,Z6846,Z3460,Z3460⟩⟩,⟨⟨(R Z772 u80 80),Z4884,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3735,(R Z7137 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z922,Z5077,Z922,Z922⟩,⟨(R u93 Z1591 93),Z5572,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z172 76),Z4254,(R (R Z7450 u16 16) u80 80),(R u76 Z172 76)⟩,⟨(R Z1038 u88 88),Z5197,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1957 102),Z5733,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2921 113),Z6552,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4567 u100 100),(R Z7597 u104 104),(R u24 Z356 24)⟩,⟨(R u93 Z1293 93),Z5313,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2237,Z6018,Z2237,Z2237⟩,⟨Z3209,Z6739,Z3209,Z3209⟩⟩,⟨⟨Z557,Z4801,(R Z7799 u104 104),Z557⟩,⟨Z1444,Z5438,Z1444,Z1444⟩,⟨(R u45 Z2386 45),Z6184,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3550,Z6871,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R (R Z7305 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z962,Z5103,Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5607 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z6390,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R (R Z4365 u63 63) u127 127),(R (R (R Z7466 u16 16) u80 80) u104 104),Z244⟩,⟨(R u24 Z1111 24),Z5220,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2035,(R Z5777 u100 100),Z2035,Z2035⟩,⟨Z2992,Z6586,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4671 u63 63) u127 127),(R Z7697 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1347,(R (R Z5339 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2269,Z6060,Z2269,Z2269⟩,⟨Z3337,(R (R Z6790 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4825 u63 63) u127 127),(R Z7831 u64 64),(R u76 Z615 76)⟩,⟨(R u93 Z1485 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2467,Z6252,Z2467,Z2467⟩,⟨Z3618,(R (R Z6941 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R (R Z7402 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u24 Z990 24),Z5131,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5645,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2758 u38 38) u56 56),Z6432,(R (R Z2758 u38 38) u56 56),(R (R Z2758 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4430 u100 100),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u102 Z289 102)⟩,⟨(R u24 Z1155 24),Z5245,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2152,(R (R Z5846 u63 63) u127 127),Z2152,Z2152⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6619 u104 104),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4756,(R Z7733 u104 104),(R u76 Z496 76)⟩,⟨Z1380,Z5366,Z1380,Z1380⟩,⟨(R u109 Z2316 109),(R Z6098 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,(R Z6817 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z719 u80 80),Z4852,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2509 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3689,(R (R Z7077 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4186 u63 63) u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z1006 24),(R Z5166 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1830,(R (R Z5697 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u102 Z2780 102),Z6512,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z323,(R (R Z4511 u63 63) u127 127),Z7535,Z323⟩,⟨(R u24 Z1207 24),(R Z5271 u100 100),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2188,Z5978,Z2188,Z2188⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6664,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4779,(R Z7769 u104 104),(R Z536 u12 12)⟩,⟨Z1412,(R (R Z5407 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z6140 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3467,Z6850,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4896,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5536,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2530 49),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3756,(R Z7146 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,Z7263,(R u65 Z24 65)⟩,⟨Z927,Z5083,Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5580 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z6362,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z4314,(R (R Z7454 u16 16) u80 80),Z179⟩,⟨(R u29 Z1044 29),Z5202,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5741,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2942,Z6560,Z2942,Z2942⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R Z4588 u63 63) u100 100) u127 127),Z7616,(R u24 Z363 24)⟩,⟨Z1310,(R Z5317 u100 100),Z1310,Z1310⟩,⟨Z2241,(R Z6026 u64 64),Z2241,Z2241⟩,⟨(R u120 Z3310 120),(R (R Z6764 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u76 Z594 76),Z4808,(R Z7804 u104 104),(R u76 Z594 76)⟩,⟨(R u76 Z1451 76),(R Z5446 u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2409 109),Z6198,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3569,Z6875,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7347,(R u1 Z42 1)⟩,⟨Z970,Z5108,Z970,Z970⟩,⟨(R Z1735 u38 38),(R Z5615 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u60 Z2648 60),(R Z6398 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4377,(R (R Z7471 u16 16) u80 80),(R Z270 u38 38)⟩,⟨Z1138,(R Z5225 u100 100),Z1138,Z1138⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5821 u103 103),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z2996 u124 124),Z6596,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z455,(R (R Z4691 u63 63) u127 127),(R Z7706 u104 104),Z455⟩,⟨Z1353,Z5346,Z1353,Z1353⟩,⟨(R (R Z2289 u100 100) u124 124),Z6068,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3353,Z6795,Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4830 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R (R Z5472 u63 63) u100 100) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6260,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3633,Z6950,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4018 u103 103),(R (R Z7406 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u24 Z994 24),(R Z5138 u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1817 u103 103),(R Z5655 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2764 120),Z6440,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u102 Z293 102),Z4447,Z7496,(R u102 Z293 102)⟩,⟨Z1192,Z5253,Z1192,Z1192⟩,⟨Z2159,(R (R Z5862 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u60 Z3056 60),(R Z6624 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4761,Z7739,(R u76 Z500 76)⟩,⟨Z1385,(R (R Z5372 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,Z6833,Z3427,Z3427⟩⟩,⟨⟨Z724,(R (R Z4860 u100 100) u103 103),Z724,Z724⟩,⟨(R u29 Z1505 29),Z5515,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R (R Z6299 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3708,Z7085,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4202,(R (R Z7437 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1017,Z5176,Z1017,Z1017⟩,⟨Z1834,(R (R Z5709 u100 100) u103 103),Z1834,Z1834⟩,⟨(R u120 Z2820 120),Z6522,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z332,Z4526,(R Z7551 u64 64),Z332⟩,⟨(R u24 Z1215 24),(R Z5286 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨Z3158,Z6676,Z3158,Z3158⟩⟩,⟨⟨(R u76 Z542 76),Z4785,(R Z7774 u104 104),(R u76 Z542 76)⟩,⟨(R u60 Z1417 60),Z5419,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6148,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3493,(R Z6856 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5058,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,(R (R Z5543 u100 100) u103 103),Z1552,Z1552⟩,⟨(R u113 Z2550 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3761,(R Z7157 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,(R Z7291 u64 64),(R u65 Z28 65)⟩,⟨Z933,Z5090,Z933,Z933⟩,⟨(R Z1655 u80 80),Z5593,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),Z6374,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z4325,(R (R Z7458 u16 16) u80 80),Z194⟩,⟨(R u93 Z1082 93),Z5208,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1975 102),(R (R Z5752 u63 63) u127 127),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u60 Z2962 60),(R Z6568 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4643 u103 103),(R Z7622 u64 64),(R u24 Z372 24)⟩,⟨Z1327,Z5325,Z1327,Z1327⟩,⟨(R u60 Z2245 60),Z6038,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3320,(R (R Z6782 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z601 76),Z4814,(R (R Z7816 u64 64) u104 104),(R u76 Z601 76)⟩,⟨(R u29 Z1468 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3578,(R (R Z6932 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R Z7375 u104 104),(R u65 Z62 65)⟩,⟨Z980,(R Z5117 u100 100),Z980,Z980⟩,⟨(R u102 Z1756 102),(R Z5627 u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2678 u100 100) u124 124),Z6414,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z281,Z4402,(R (R Z7477 u16 16) u80 80),Z281⟩,⟨(R Z1143 u88 88),Z5230,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2110 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3009 60),(R Z6604 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z478,(R (R Z4707 u63 63) u127 127),Z7712,Z478⟩,⟨Z1357,Z5352,Z1357,Z1357⟩,⟨(R u45 Z2302 45),Z6078,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3372,(R Z6805 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4838,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5486 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),Z6268,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3642,Z7054,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4043,(R (R Z7412 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z998,Z5143,Z998,Z998⟩,⟨Z1822,(R (R Z5662 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6494,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨Z309,(R (R Z4466 u63 63) u127 127),Z7519,Z309⟩,⟨(R Z1197 u88 88),(R Z5260 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2177,Z5958,Z2177,Z2177⟩,⟨(R u60 Z3066 60),Z6638,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z504,Z4769,(R Z7743 u104 104),Z504⟩,⟨Z1395,(R (R (R Z5381 u63 63) u100 100) u127 127),Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z6118,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,Z6841,Z3452,Z3452⟩⟩,⟨⟨Z750,(R (R (R Z4867 u63 63) u100 100) u127 127),Z750,Z750⟩,⟨(R u29 Z1509 29),(R Z5522 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3716,Z7091,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,Z4211,(R (R Z7442 u16 16) u80 80),Z141⟩,⟨Z1024,(R (R Z5182 u63 63) u127 127),Z1024,Z1024⟩,⟨Z1838,(R Z5715 u100 100),Z1838,Z1838⟩,⟨(R u120 Z2871 120),Z6534,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z347,Z4534,(R Z7565 u64 64),Z347⟩,⟨(R (R u24 Z1226 24) u56 56),Z5293,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2212,(R Z5998 u104 104),Z2212,Z2212⟩,⟨(R Z3182 u64 64),Z6694,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4789 u100 100),Z7779,(R u76 Z546 76)⟩,⟨Z1424,Z5424,Z1424,Z1424⟩,⟨(R u109 Z2361 109),Z6158,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,(R Z6860 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z883,(R Z5065 u103 103),Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3769,(R (R Z7188 u16 16) u80 80),Z3769,Z3769⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37246 ok37246)
