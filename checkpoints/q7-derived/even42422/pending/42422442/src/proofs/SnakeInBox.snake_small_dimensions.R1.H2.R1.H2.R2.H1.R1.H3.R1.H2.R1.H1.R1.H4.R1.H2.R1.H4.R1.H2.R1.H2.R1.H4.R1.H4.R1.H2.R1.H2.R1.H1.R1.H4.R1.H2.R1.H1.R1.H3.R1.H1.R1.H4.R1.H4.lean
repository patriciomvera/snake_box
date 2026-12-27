import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s18151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848888547180572) (lf 57349) (lf 57349)) (node (lf 9002857885867424759956) (lf 1153022668803866632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827019) (lf 3359035)) (node (node (lf 1122439) (lf 1008918473160097838) (lf 1122439) (lf 1122439)) (node (lf 12685050012) (lf 130851816718356) (lf 12685050012) (lf 12685050012)) (lf 7852597349) (lf 3473789)) (node (node (lf 6641530511650192507012) (lf 85221278679048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 48933166948361) (lf 127556503011396) (lf 48933166948361) (lf 48933166948361)) (lf 1040495) (lf 100066497314860)) (node (node (lf 352291) (lf 1130531062167699512) (lf 352291) (lf 352291)) (node (lf 5839167571) (lf 8560226106682844512324) (lf 5839167571) (lf 5839167571)) (lf 2056427) (lf 1008918479804039244))) (node (node (node (lf 1597579) (lf 4295344172) (lf 1597579) (lf 1597579)) (node (lf 9076626847213796245654) (lf 1044909887320686600) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 3375437)) (node (node (lf 10537246859) (lf 7896125296833490157620) (lf 10537246859) (lf 10537246859)) (node (lf 175926223028284) (lf 129752439291926) (lf 175926223028284) (lf 175926223028284)) (lf 16443547813) (lf 83567380381720)) (node (node (lf 118207768879239) (lf 1130494775867523092) (lf 118207768879239) (lf 118207768879239)) (node (lf 936859236700815496) (lf 130855843250256) (lf 936859236700815496) (lf 936859236700815496)) (lf 202317388120144) (lf 107214463828020)) (node (node (lf 11208532105) (lf 1130534361642156102) (lf 11208532105) (lf 11208532105)) (node (lf 102762974726248130400632852) (lf 8707908146763358076998) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162371) (lf 7379400274593406222360))) (node (node (node (lf 13221568645) (lf 123151745286188) (lf 13221568645) (lf 13221568645)) (node (lf 12416622745) (lf 140746884317196) (lf 12416622745) (lf 12416622745)) (lf 193520556802128) (lf 3539291)) (node (node (lf 1171593) (lf 918844280247222336) (lf 1171593) (lf 1171593)) (node (lf 112713432342661) (lf 1153035863883120662) (lf 112713432342661) (lf 112713432342661)) (lf 16040911047) (lf 1008889885857701912)) (node (node (lf 31337759285257) (lf 1130538756467507222) (lf 31337759285257) (lf 31337759285257)) (node (lf 130306155323589) (lf 17181818990) (lf 130306155323589) (lf 130306155323589)) (lf 1103514964915290292) (lf 963877534855512118)) (node (node (lf 15771984011) (lf 1130534364192292972) (lf 15771984011) (lf 15771984011)) (lf 65426915254295) (lf 3391773) (lf 9371756720948718764056))) (node (node (node (lf 10134560903) (lf 1008905279020367918) (lf 10134560903) (lf 10134560903)) (node (lf 1466539) (lf 8781478919489890746382) (lf 1466539) (lf 1466539)) (lf 1892581) (lf 3457393)) (node (node (lf 46732801187861) (lf 9371900862525073948744) (lf 46732801187861) (lf 46732801187861)) (node (lf 1035945575395639430) (lf 107763280150566) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943819) (lf 918841536836894748)) (node (node (lf 1269899) (lf 140754334023716) (lf 1269899) (lf 1269899)) (node (lf 1504246260973486094) (lf 891813887195267128) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 16577896681) (lf 139646432993344)) (node (node (lf 1482805) (lf 107761266884616) (lf 1482805) (lf 1482805)) (lf 53332287348761) (lf 3260711) (lf 810733698323677212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527172387765978988572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34638441930791) (lf 8560172030501967134728) (lf 34638441930791) (lf 34638441930791)) (lf 2056403) (lf 3350935)) (node (node (lf 13490004101) (lf 1008923970718318638) (lf 13490004101) (lf 13490004101)) (node (lf 8523358271) (lf 936830092259754004) (lf 8523358271) (lf 8523358271)) (lf 7315693605) (lf 3383707)) (node (node (lf 7822230220957683957892) (lf 1130534357481406472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 57729796874249) (lf 17181474884) (lf 57729796874249) (lf 57729796874249)) (lf 139654017663206) (lf 112163272884268)) (node (node (lf 1466531) (lf 1130538758749208632) (lf 1466531) (lf 1466531)) (node (lf 16309215443) (lf 1062957271447437380) (lf 16309215443) (lf 16309215443)) (lf 1711431637323710524) (lf 963886881576763476))) (node (node (node (lf 1089541) (lf 123151745138732) (lf 1089541) (lf 1089541)) (node (lf 31339772813337) (lf 1107960283043397640) (lf 31339772813337) (lf 31339772813337)) (lf 15101304989) (lf 3408207)) (node (node (lf 13758603405) (lf 900819985864589366) (lf 13758603405) (lf 13758603405)) (node (lf 565315) (lf 7305658333195195957270) (lf 565315) (lf 565315)) (lf 7986815079) (lf 89620398735384)) (node (node (lf 963853893275631750) (lf 1130531059751780372) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 630859) (lf 15838576728) (lf 630859) (lf 630859)) (lf 16443662515) (lf 954862082686738484)) (node (node (lf 1908903) (lf 1130533262801600592) (lf 1908903) (lf 1908903)) (node (lf 121510330671253) (lf 1062963868517204048) (lf 121510330671253) (lf 121510330671253)) (lf 3482023) (lf 83567179038744))) (node (node (node (lf 13221666949) (lf 963880277192015916) (lf 13221666949) (lf 13221666949)) (node (lf 516147) (lf 6789077437138304417806) (lf 516147) (lf 516147)) (lf 123709958095056) (lf 3490145)) (node (node (lf 1712265) (lf 1144024264971190336) (lf 1712265) (lf 1712265)) (node (lf 8412670170696942895236) (lf 140747555405846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 89620667007004)) (node (node (lf 10330573028832560988180) (lf 16845684774) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8117504253868195217548) (lf 1153030367264423972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13798732086116386390070) (lf 109955995140131)) (node (node (lf 11068532865973856059404) (lf 140754334629998) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 135804653068487) (lf 3522845) (lf 918817891968090136))) (node (node (node (lf 13355835527) (lf 963870381587218478) (lf 13355835527) (lf 13355835527)) (node (lf 1548349) (lf 9076689875064563744782) (lf 1548349) (lf 1548349)) (lf 1925351) (lf 3277173)) (node (node (lf 99516339626131) (lf 8265096220299510841420) (lf 99516339626131) (lf 99516339626131)) (node (lf 57729259987013) (lf 17181229094) (lf 57729259987013) (lf 57729259987013)) (lf 893005) (lf 963856087936163868)) (node (node (lf 1279072875734867980) (lf 1130517866820010022) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 6510223437) (lf 1062950674377670712) (lf 6510223437) (lf 6510223437)) (lf 17248985321) (lf 954873085252239432)) (node (node (lf 31339638464533) (lf 129751499767816) (lf 31339638464533) (lf 31339638464533)) (lf 48933972287513) (lf 3391789) (lf 1008892084880769052)))) (node (node (node (node (lf 1335429) (lf 9371846795140289593372) (lf 1335429) (lf 1335429)) (node (lf 30239992635415) (lf 891787498916200456) (lf 30239992635415) (lf 30239992635415)) (lf 6510321749) (lf 3473729)) (node (node (lf 13490135177) (lf 8264961099116549947444) (lf 13490135177) (lf 13490135177)) (node (lf 516143) (lf 1153051256911921172) (lf 516143) (lf 516143)) (lf 15906709733) (lf 3506559)) (node (node (lf 5838675991) (lf 140754333794312) (lf 5838675991) (lf 5838675991)) (node (lf 110514274869385) (lf 129755660517446) (lf 110514274869385) (lf 110514274869385)) (lf 17047609574) (lf 139648916504620)) (node (node (lf 15369412773) (lf 138001863344196) (lf 15369412773) (lf 15369412773)) (node (lf 46734814781461) (lf 936857580050448454) (lf 46734814781461) (lf 46734814781461)) (lf 210015244632126) (lf 1144030862041055299))) (node (node (node (lf 4630585349) (lf 918833285130780716) (lf 4630585349) (lf 4630585349)) (node (lf 1405158271937331224) (lf 9003074032256896827400) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1008927826794610844) (lf 3408215)) (node (node (lf 3154239499) (lf 1144014369366474806) (lf 3154239499) (lf 3154239499)) (node (lf 1614019) (lf 7674737329858134196246) (lf 1614019) (lf 1614019)) (lf 7986798663) (lf 918817891968114712)) (node (node (lf 963870385950048390) (lf 1130504671606538262) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1679437) (lf 2097240) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 1008913530995081268)) (node (node (lf 1908901) (lf 138004547862616) (lf 1908901) (lf 1908901)) (node (lf 1098999269653364884) (lf 9003074071839315427408) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3211529) (lf 83567179055128))) (node (node (node (lf 2617319431) (lf 963882476215304236) (lf 2617319431) (lf 2617319431)) (node (lf 1564861) (lf 107761669537806) (lf 1564861) (lf 1564861)) (lf 140752589652176) (lf 3309923)) (node (node (lf 14161191059) (lf 1144026463994478656) (lf 14161191059) (lf 14161191059)) (node (lf 6912811079) (lf 9003074039953478221846) (lf 6912811079) (lf 6912811079)) (lf 1908967) (lf 819744752848519196)) (node (node (lf 828746454143238280) (lf 16845946950) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8707854109071898083468) (lf 1153029267886997542) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880279) (lf 112163272884288)) (node (node (lf 91277957943849737030778894) (lf 1153002877594271752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1108007568553951382) (lf 3473695) (lf 9371846792941266337816))) (node (node (node (lf 1122313) (lf 112155286831150) (lf 1122313) (lf 1122313)) (node (lf 532541) (lf 8707538824106122330132) (lf 532541) (lf 532541)) (lf 1990891) (lf 3342711)) (node (node (lf 99516339658901) (lf 1130485978969063432) (lf 99516339658901) (lf 99516339658901)) (node (lf 44535120453641) (lf 12348751928) (lf 44535120453641) (lf 44535120453641)) (lf 130307833233612) (lf 1008913529384468508)) (node (node (lf 990895282651873428) (lf 1130534359494672422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 794705) (lf 891820484265033796) (lf 794705) (lf 794705)) (lf 140753999134952) (lf 1144024264971190339)) (node (node (lf 64324987297813) (lf 8707601867903835865096) (lf 64324987297813) (lf 64324987297813)) (lf 761931) (lf 3457327) (lf 1144000075715166236)))) (node (node (node (node (lf 1335431) (lf 8265096193911231774748) (lf 1335431) (lf 1335431)) (node (lf 135801968320663) (lf 936823495189987336) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3195205)) (node (node (lf 1155085) (lf 1008905279020466228) (lf 1155085) (lf 1155085)) (node (lf 17047216310) (lf 107762206408726) (lf 17047216310) (lf 17047216310)) (lf 16443613413) (lf 734172511369134104)) (node (node (lf 84023517546404981246148614) (lf 140747891376140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 128107132035269) (lf 17181491270) (lf 128107132035269) (lf 128107132035269)) (lf 7449944145) (lf 123151745310766)) (node (node (lf 10847144912192639614982) (lf 108862053744710) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327403610133) (lf 1153035867104346182) (lf 64327403610133) (lf 64327403610133)) (lf 9445881521099733975230) (lf 1144031966183538774))) (node (node (node (lf 2483200005) (lf 109955995140140) (lf 2483200005) (lf 2483200005)) (node (lf 1515703) (lf 129751768203276) (lf 1515703) (lf 1515703)) (lf 1843297) (lf 3359067)) (node (node (lf 385039) (lf 8265060179407863906358) (lf 385039) (lf 385039)) (node (lf 1613893) (lf 936831191771381782) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 954870333587488792)) (node (node (lf 48929945346069) (lf 1130531059885998102) (lf 48929945346069) (lf 48929945346069)) (node (lf 100344827939109294114947140) (lf 134156257230956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662517) (lf 900827140072210486)) (node (node (lf 1908873) (lf 17181925464) (lf 1908873) (lf 1908873)) (node (lf 1761367) (lf 1071986461069115480) (lf 1761367) (lf 1761367)) (lf 3162391) (lf 1008889885857529880))) (node (node (node (lf 2617434119) (lf 1008922871206674476) (lf 2617434119) (lf 2617434119)) (node (lf 1564851) (lf 130851414065166) (lf 1564851) (lf 1564851)) (lf 942183) (lf 3342697)) (node (node (lf 29139004497941) (lf 1144037459110920256) (lf 29139004497941) (lf 29139004497941)) (node (lf 1035945575462789314) (lf 114360215797796) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1925227) (lf 107212853215260)) (node (node (lf 101165338640520) (lf 15838961772) (lf 101165338640520) (lf 101165338640520)) (node (lf 7449747471) (lf 140748629147686) (lf 7449747471) (lf 7449747471)) (lf 16577650871) (lf 117660831105088)) (node (node (lf 12148170899) (lf 7674521149379438624776) (lf 12148170899) (lf 12148170899)) (lf 53332287348821) (lf 3195173) (lf 9371864807339775852568))) (node (node (node (lf 9740205143286557491204) (lf 139646432968750) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094009373) (lf 114359142055956) (lf 4094009373) (lf 4094009373)) (lf 1990819) (lf 3375485)) (node (node (lf 117110136316053) (lf 1130511267736879112) (lf 117110136316053) (lf 117110136316053)) (node (lf 48933703852101) (lf 17181376568) (lf 48933703852101) (lf 48933703852101)) (lf 130307833233612) (lf 3087368227)) (node (node (lf 19193643022) (lf 140754334040102) (lf 19193643022) (lf 19193643022)) (node (lf 14027432137) (lf 9002902928456405270596) (lf 14027432137) (lf 14027432137)) (lf 140753999036600) (lf 963882476215304259)) (node (node (lf 134702859460757) (lf 1153012773199069192) (lf 134702859460757) (lf 134702859460757)) (lf 1810635) (lf 3424567) (lf 7379517370382741323804))))) (node (node (node (node (node (lf 155653) (lf 963856087936139292) (lf 155653) (lf 155653)) (node (lf 9002839869819446395028) (lf 7305793433487435923464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056415) (lf 3391803)) (node (node (lf 13490004103) (lf 1144026463994478638) (lf 13490004103) (lf 13490004103)) (node (lf 4362592311) (lf 134150351650836) (lf 4362592311) (lf 4362592311)) (lf 7047258181) (lf 3506557)) (node (node (lf 7822122132367603810436) (lf 137997836812296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 57729259970569) (lf 129755526299716) (lf 57729259970569) (lf 57729259970569)) (lf 8523735087) (lf 10939269164)) (node (node (lf 417827) (lf 1130533261190987832) (lf 417827) (lf 417827)) (node (lf 14430150867) (lf 8707800059272789360708) (lf 14430150867) (lf 14430150867)) (lf 208914994790460) (lf 1144026466477916236))) (node (node (node (lf 1335443) (lf 109955994992684) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651826838) (lf 1062924286098604040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761885) (lf 3391821)) (node (node (lf 13758472331) (lf 8265060178308352278580) (lf 13758472331) (lf 13758472331)) (node (lf 175926223028280) (lf 130851950936086) (lf 175926223028280) (lf 175926223028280)) (lf 15369543845) (lf 810737553325326360)) (node (node (lf 118209782161559) (lf 1130504671472320532) (lf 118209782161559) (lf 118209782161559)) (node (lf 1044945627757707400) (lf 135253889826896) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7986913395) (lf 900827139937992756)) (node (node (lf 15637733541) (lf 1130537660177088582) (lf 15637733541) (lf 15637733541)) (node (lf 134704470319301) (lf 8781713137456840015942) (lf 134704470319301) (lf 134704470319301)) (lf 3350935) (lf 8264843990133075312664))) (node (node (node (lf 10000375941) (lf 139646432968748) (lf 10000375941) (lf 10000375941)) (node (lf 1515673) (lf 1153055654421626892) (lf 1515673) (lf 1515673)) (lf 193520556769360) (lf 3318163)) (node (node (lf 1712271) (lf 954873077803057216) (lf 1712271) (lf 1712271)) (node (lf 117111478853765) (lf 1044917583902081046) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 1008913529116033048)) (node (node (lf 48929945329673) (lf 140747891458070) (lf 48929945329673) (lf 48929945329673)) (node (lf 114912724033677) (lf 135256305746036) (lf 114912724033677) (lf 114912724033677)) (lf 2023543) (lf 1008913531129298998)) (node (node (lf 24741897609229) (lf 1130537662727225452) (lf 24741897609229) (lf 24741897609229)) (lf 65426780905495) (lf 3440925) (lf 7527091320773662916632))) (node (node (node (lf 13355786375) (lf 100059853537326) (lf 13355786375) (lf 13355786375)) (node (lf 2056371) (lf 9076626824669780443150) (lf 2056371) (lf 2056371)) (lf 1925349) (lf 3482023)) (node (node (lf 86321931657363) (lf 9371909869724328706120) (lf 86321931657363) (lf 86321931657363)) (node (lf 1646665) (lf 11140792358) (lf 1646665) (lf 1646665)) (lf 16040943787) (lf 954852741669879836)) (node (node (lf 1286173) (lf 1130504672680280102) (lf 1286173) (lf 1286173)) (node (lf 1504262754050588686) (lf 8707755016679445807160) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 17249001705) (lf 918844280247222339)) (node (node (lf 31339638579237) (lf 108860778528776) (lf 31339638579237) (lf 31339638579237)) (lf 48934106505241) (lf 3309863) (lf 85766202294300)))) (node (node (node (node (lf 1106053) (lf 7822320292945868685340) (lf 1106053) (lf 1106053)) (node (lf 31339772698647) (lf 8707745983091911983112) (lf 31339772698647) (lf 31339772698647)) (lf 2056395) (lf 3375425)) (node (node (lf 1253513) (lf 1144031961552699438) (lf 1253513) (lf 1253513)) (node (lf 4228309039) (lf 1153035863748902932) (lf 4228309039) (lf 4228309039)) (lf 7852564549) (lf 3408255)) (node (node (lf 7822230220957885309060) (lf 1130537656016338952) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 57730333745161) (lf 114362497499206) (lf 57730333745161) (lf 57730333745161)) (lf 139654017663206) (lf 117653516083244)) (node (node (lf 1351717) (lf 891820488761327684) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 1071964470836396100) (lf 14430134419) (lf 14430134419)) (lf 2089087) (lf 1008922871206674499))) (node (node (node (lf 872488965) (lf 139646432821292) (lf 872488965) (lf 872488965)) (node (lf 35737953558553) (lf 140746615881736) (lf 35737953558553) (lf 35737953558553)) (lf 14832804045) (lf 3457359)) (node (node (lf 112710479093893) (lf 918834384642506806) (lf 112710479093893) (lf 112710479093893)) (node (lf 581699) (lf 7305739397988488773654) (lf 581699) (lf 581699)) (lf 7047274567) (lf 83567380529176)) (node (node (lf 963870386017198226) (lf 1130534358286712852) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 15772262603) (lf 15972810840) (lf 15772262603) (lf 15772262603)) (lf 16577880275) (lf 963869287243235380)) (node (node (lf 15637733513) (lf 140751448268880) (lf 15637733513) (lf 15637733513)) (node (lf 134704470204565) (lf 1107999865461997648) (lf 134704470204565) (lf 134704470204565)) (lf 3514795) (lf 900803493190008856))) (node (node (node (lf 13221798021) (lf 1008916274136809516) (lf 13221798021) (lf 13221798021)) (node (lf 516139) (lf 7305586271203111387150) (lf 516139) (lf 516139)) (lf 140752589668572) (lf 3514795)) (node (node (lf 114358739894408) (lf 954875276826345536) (lf 114358739894408) (lf 114358739894408)) (node (lf 8412670172895966150788) (lf 8707908120375079010326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 810737553593761820)) (node (node (lf 84122774184073) (lf 13154607172) (lf 84122774184073) (lf 84122774184073)) (node (lf 8707800064226900869260) (lf 140748494929956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13798732086116386258998) (lf 109955995164736)) (node (node (lf 61026049777679) (lf 140753864188020) (lf 61026049777679) (lf 61026049777679)) (lf 135804116066455) (lf 3359007) (lf 954846689523925016))) (node (node (node (lf 11208417415) (lf 1008906378532012078) (lf 11208417415) (lf 11208417415)) (node (lf 4362575925) (lf 1107963581578280974) (lf 4362575925) (lf 4362575925)) (lf 1990887) (lf 3162487)) (node (node (lf 117108525670547) (lf 9371909876321398472788) (lf 117108525670547) (lf 117108525670547)) (node (lf 40136939708425) (lf 107764488110136) (lf 40136939708425) (lf 40136939708425)) (lf 892973) (lf 963877533110681628)) (node (node (lf 10478164998020038557708) (lf 137999850078246) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 663629) (lf 8707908139066776682552) (lf 663629) (lf 663629)) (lf 17248985273) (lf 963880277192015939)) (node (node (lf 64325255864357) (lf 130851011411976) (lf 64325255864357) (lf 64325255864357)) (lf 53332287234073) (lf 3457325) (lf 85766202310684)))) (node (node (node (node (lf 1597573) (lf 7896125283639350624284) (lf 1597573) (lf 1597573)) (node (lf 65424633159703) (lf 8560181037701221892104) (lf 65424633159703) (lf 65424633159703)) (lf 6510321741) (lf 3506497)) (node (node (lf 1006739467) (lf 900818886352961588) (lf 1006739467) (lf 1006739467)) (node (lf 8523341871) (lf 1153055654958497812) (lf 8523341871) (lf 8523341871)) (lf 16443580645) (lf 3539327)) (node (node (lf 47832447000599) (lf 1130484879725854732) (lf 47832447000599) (lf 47832447000599)) (node (lf 128107132035271) (lf 130855172161606) (lf 128107132035271) (lf 128107132035271)) (lf 139654017663206) (lf 100066497314862)) (node (node (lf 1026919682161262724) (lf 1130531062973005892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 64327135158293) (lf 8560226107782356140102) (lf 64327135158293) (lf 64327135158293)) (lf 141304358953199) (lf 1008923977362178134))) (node (node (node (lf 1409392645) (lf 1008905279020367916) (lf 1409392645) (lf 1409392645)) (node (lf 101717107974297) (lf 1153055654153191432) (lf 101717107974297) (lf 101717107974297)) (lf 15101321431) (lf 3424599)) (node (node (lf 122891) (lf 8265042165009354391606) (lf 122891) (lf 122891)) (node (lf 1630403) (lf 891795195497594902) (lf 1630403) (lf 1630403)) (lf 7986798631) (lf 918841536568459288)) (node (node (lf 1253401) (lf 1130511268676403222) (lf 1253401) (lf 1253401)) (node (lf 59928820162629) (lf 129757942218856) (lf 59928820162629) (lf 59928820162629)) (lf 7852433461) (lf 1144013272338382900)) (node (node (lf 15637717129) (lf 138004682096728) (lf 15637717129) (lf 15637717129)) (node (lf 1098995421161226388) (lf 1153051260938453072) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449) (lf 900803493190025240))) (node (node (node (lf 4764803079) (lf 1008918473160097836) (lf 4764803079) (lf 4764803079)) (node (lf 1548467) (lf 108861181181966) (lf 1548467) (lf 1548467)) (lf 843877) (lf 3178857)) (node (node (lf 14161207443) (lf 963886874261880896) (lf 14161207443) (lf 14161207443)) (node (lf 98531217821732469624815622) (lf 1153051257046138902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638241481) (lf 819740898585133084)) (node (node (lf 84122707067016) (lf 1269848) (lf 84122707067016) (lf 84122707067016)) (node (lf 5436432399) (lf 1153030367398641702) (lf 5436432399) (lf 5436432399)) (lf 16577880247) (lf 116559171977280)) (node (node (lf 1466419) (lf 82472499068936) (lf 1466419) (lf 1466419)) (lf 1108003719927611542) (lf 3490079) (lf 7822338305145354944536))) (node (node (node (lf 1188963496369373188) (lf 116553870213166) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4094074925) (lf 90169885884436) (lf 4094074925) (lf 4094074925)) (lf 1925315) (lf 3449251)) (node (node (lf 117108525703317) (lf 1130494775062216712) (lf 117108525703317) (lf 117108525703317)) (node (lf 57730333745223) (lf 129754720993336) (lf 57730333745223) (lf 57730333745223)) (lf 15906717924) (lf 1144003926019784732)) (node (node (lf 990895282651873420) (lf 1130537658029604902) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436448841) (lf 8560181070686570725444) (lf 5436448841) (lf 5436448841)) (lf 1153056760913526968) (lf 1144024269602144328)) (node (node (lf 134702322573461) (lf 1153011673687425032) (lf 134702322573461) (lf 134702322573461)) (lf 190221686292554) (lf 3506479) (lf 810733699129049116)))) (node (node (node (node (lf 1597575) (lf 9371909845535072895004) (lf 1597575) (lf 1597575)) (node (lf 7010591510958326464662) (lf 8560226073697495678984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761941) (lf 3342661)) (node (node (lf 42334217674757) (lf 1144013269854847028) (lf 42334217674757) (lf 42334217674757)) (node (lf 1441187619047702584) (lf 108861718052886) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676933) (lf 702645109250031640)) (node (node (lf 100615582834835) (lf 140754333827084) (lf 100615582834835) (lf 100615582834835)) (node (lf 114912455598217) (lf 13959364688) (lf 114912455598217) (lf 114912455598217)) (lf 7315726417) (lf 139648916504622)) (node (node (lf 1035927981061849222) (lf 138001997561926) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327135043605) (lf 1044943972181147718) (lf 64327135043605) (lf 64327135043605)) (lf 9408965512754617893054) (lf 1144037463741677664))) (node (node (node (lf 4630683653) (lf 112155286831148) (lf 4630683653) (lf 4630683653)) (node (lf 12416639129) (lf 135249326424076) (lf 12416639129) (lf 12416639129)) (lf 1585320401323098192) (lf 3391835)) (node (node (lf 9597698182) (lf 7896161326730020814902) (lf 9597698182) (lf 9597698182)) (node (lf 97926681079912863791333380) (lf 8707800033984021921814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 963859940656201752)) (node (node (lf 31337759301641) (lf 1130533258909286422) (lf 31337759301641) (lf 31337759301641)) (node (lf 100344827939109294114947084) (lf 135255768875116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443547861) (lf 954863187500105782)) (node (node (lf 1044936279761125512) (lf 1130534363923857512) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 48934106587207) (lf 1099008059235991640) (lf 48934106587207) (lf 48934106587207)) (lf 3277079) (lf 1143997876691910680))) (node (node (node (lf 4764917767) (lf 1144031961552699436) (lf 4764917767) (lf 4764917767)) (node (lf 1564843) (lf 135249460641806) (lf 1564843) (lf 1564843)) (lf 843843) (lf 3285391)) (node (node (lf 46731190542357) (lf 7896125307828606435400) (lf 46731190542357) (lf 46731190542357)) (node (lf 963880284776317062) (lf 11006574628) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449976939) (lf 900805692213452828)) (node (node (lf 101165338624136) (lf 16846258284) (lf 101165338624136) (lf 101165338624136)) (node (lf 7449698375) (lf 7305793459875714990136) (lf 7449698375) (lf 7449698375)) (lf 140204310192311) (lf 123151745310784)) (node (node (lf 16308936883) (lf 8707538817509052563464) (lf 16308936883) (lf 16308936883)) (lf 48934106603593) (lf 3260709) (lf 8265105198911463276568))) (node (node (node (lf 1188989885655097350) (lf 963880277192015918) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 499757) (lf 9932832788) (lf 499757) (lf 499757)) (lf 8929278100447367282850) (lf 3391869)) (node (node (lf 117108525670533) (lf 891797947497889800) (lf 117108525670533) (lf 117108525670533)) (node (lf 57729796874309) (lf 108864805060676) (lf 57729796874309) (lf 57729796874309)) (lf 15906668748) (lf 10939121708)) (node (node (lf 157234323701774) (lf 1130511270958104632) (lf 157234323701774) (lf 157234323701774)) (node (lf 15101206733) (lf 9076689904751377694788) (lf 15101206733) (lf 15101206733)) (lf 140753864818872) (lf 963882483530252364)) (node (node (lf 134702322458773) (lf 7305739390291907379208) (lf 134702322458773) (lf 134702322458773)) (lf 2056413) (lf 3178809) (lf 8264961085922410414108))))) (node (node (node (node (node (lf 548871) (lf 1008892084880932892) (lf 548871) (lf 548871)) (node (lf 9002857885867424645268) (lf 7674728314962298044424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1826971) (lf 3473723)) (node (node (lf 10268778631) (lf 1008922871206674478) (lf 10268778631) (lf 10268778631)) (node (lf 4362592303) (lf 135249863294996) (lf 4362592303) (lf 4362592303)) (lf 7047258149) (lf 3539325)) (node (node (lf 7822230220957885309074) (lf 1130531058946473992) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 57730333810761) (lf 134153572876356) (lf 57730333810761) (lf 57730333810761)) (lf 909359) (lf 109955994976291)) (node (node (lf 1351843) (lf 1130534360702631992) (lf 1351843) (lf 1351843)) (node (lf 16309199059) (lf 1153035866970128452) (lf 16309199059) (lf 16309199059)) (lf 208914994659388) (lf 1144026463994478659))) (node (node (node (lf 1597587) (lf 116553870065708) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 1071931485487562760) (lf 1515577) (lf 1515577)) (lf 15101305045) (lf 3457357)) (node (node (lf 10537246853) (lf 9371909858729212428340) (lf 10537246853) (lf 10537246853)) (node (lf 175926223011896) (lf 135249997512726) (lf 175926223011896) (lf 175926223011896)) (lf 1892455) (lf 819738699561877528)) (node (node (lf 118209782145171) (lf 1130517865612050452) (lf 118209782145171) (lf 118209782145171)) (node (lf 1044949476249747592) (lf 17181573200) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7852679219) (lf 918833290969448500)) (node (node (lf 1515687) (lf 1130538759688732742) (lf 1515687) (lf 1515687)) (node (lf 117112149942421) (lf 1153055658313941062) (lf 117112149942421) (lf 117112149942421)) (lf 3416479) (lf 9371648634557661675544))) (node (node (node (lf 13221601413) (lf 918844280247222316) (lf 13221601413) (lf 13221601413)) (node (lf 516157) (lf 82472901722126) (lf 516157) (lf 516157)) (lf 141302345490641) (lf 3375457)) (node (node (lf 1155209) (lf 963880277192015936) (lf 1155209) (lf 1155209)) (node (lf 7822338331541218279556) (lf 1062931982679998486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781959) (lf 1144003925751349272)) (node (node (lf 48932092846101) (lf 140754333909014) (lf 48932092846101) (lf 48932092846101)) (node (lf 130305886822541) (lf 7305793448880598712356) (lf 130305886822541) (lf 130305886822541)) (lf 69826975031351) (lf 1144014371850010678)) (node (node (lf 59926403915789) (lf 140754334613612) (lf 59926403915789) (lf 59926403915789)) (lf 12617969311018801217558) (lf 3473693) (lf 8264961083723387158552))) (node (node (node (lf 10134610055) (lf 900819985864507438) (lf 10134610055) (lf 10134610055)) (node (lf 2056347) (lf 1153029266276384782) (lf 2056347) (lf 2056347)) (lf 1876163) (lf 3178869)) (node (node (lf 99516071190675) (lf 9371954905720602493000) (lf 99516071190675) (lf 99516071190675)) (node (lf 44535120453701) (lf 129753513033766) (lf 44535120453701) (lf 44535120453701)) (lf 9224444023324234301610) (lf 954848888547205148)) (node (node (lf 1279055281468375052) (lf 1130511269750145062) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1712209) (lf 936849883469054008) (lf 1712209) (lf 1712209)) (lf 17249001657) (lf 918844288233209928)) (node (node (lf 64324987412517) (lf 9127526408) (lf 64324987412517) (lf 64324987412517)) (lf 53332287332425) (lf 3326247) (lf 900805692213264412)))) (node (node (node (node (lf 1138821) (lf 7896107269240841109532) (lf 1138821) (lf 1138821)) (node (lf 65424767508519) (lf 1153029265873731592) (lf 65424767508519) (lf 65424767508519)) (lf 9224371956932425629850) (lf 3408193)) (node (node (lf 13490135177) (lf 1144037459110920238) (lf 13490135177) (lf 13490135177)) (node (lf 516151) (lf 1062930883168370708) (lf 516151) (lf 516151)) (lf 7852564517) (lf 3441023)) (node (node (lf 1237015) (lf 1130538755527983112) (lf 1237015) (lf 1237015)) (node (lf 114912455614661) (lf 13288276038) (lf 114912455614661) (lf 114912455614661)) (lf 16040935654) (lf 123151745122339)) (node (node (lf 10773348923200854310916) (lf 1130512371275055172) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1744981) (lf 140750642413636) (lf 1744981) (lf 1744981)) (lf 210015244697710) (lf 1008922877850550356))) (node (node (node (lf 1409359877) (lf 98960341893164) (lf 1409359877) (lf 1409359877)) (node (lf 35737953542169) (lf 8707908112678497615880) (lf 35737953542169) (lf 35737953542169)) (lf 14832803997) (lf 3539279)) (node (node (lf 918820095354028164) (lf 963870381587300406) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 614467) (lf 7674674279463350894614) (lf 614467) (lf 614467)) (lf 7047274535) (lf 900809545872900120)) (node (node (lf 7896026202252887867526) (lf 1130538756333289492) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13758980235) (lf 16375513176) (lf 13758980235) (lf 13758980235)) (lf 16577880243) (lf 963869282075697204)) (node (node (lf 1515685) (lf 140754334384208) (lf 1515685) (lf 1515685)) (node (lf 1098999269653364932) (lf 140751447720016) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3547567) (lf 918817891967926296))) (node (node (node (lf 1006706695) (lf 1144024264971190316) (lf 1006706695) (lf 1006706695)) (node (lf 417835) (lf 675618015336906766) (lf 417835) (lf 417835)) (lf 1153045214564942032) (lf 3539297)) (node (node (lf 1543675923) (lf 963882476215304256) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 8781695096670051434518) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 810733699330375708)) (node (node (lf 101715094462613) (lf 16845930564) (lf 101715094462613) (lf 101715094462613)) (node (lf 8707854109071898132620) (lf 8781713118765142343716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13798700558169410289718) (lf 109964249595968)) (node (node (lf 11142328850567594852390) (lf 140754334679156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1108007568553951430) (lf 3408159) (lf 1008889885857677336))) (node (node (node (lf 13355901063) (lf 1144014369366392878) (lf 13355901063) (lf 13355901063)) (node (lf 4362575917) (lf 140747018534926) (lf 4362575917) (lf 4362575917)) (lf 1892547) (lf 3211639)) (node (node (lf 117110136283283) (lf 1130481580922486792) (lf 117110136283283) (lf 117110136283283)) (node (lf 48933703852103) (lf 108863999754296) (lf 48933703852103) (lf 48933703852103)) (lf 7315497005) (lf 1008895937198424092)) (node (node (lf 846763051944411276) (lf 1130531060959739942) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 6510223433) (lf 8781713129760258621496) (lf 6510223433) (lf 6510223433)) (lf 16443580601) (lf 963880284506996808)) (node (node (lf 64325255864341) (lf 135249057988616) (lf 64325255864341) (lf 64325255864341)) (lf 12691792317210438565960) (lf 3359023) (lf 954848888547033116)))) (node (node (node (node (lf 1138823) (lf 8265060165114212745244) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 8707754990291166740488) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 794717) (lf 3522881)) (node (node (lf 13624500363) (lf 918833285130879028) (lf 13624500363) (lf 13624500363)) (node (lf 1040447) (lf 91269531746326) (lf 1040447) (lf 1040447)) (lf 15638241477) (lf 117660831105059)) (node (node (lf 3691175955) (lf 1130533258238197772) (lf 3691175955) (lf 3691175955)) (node (lf 114912455614601) (lf 134153707094086) (lf 114912455614601) (lf 114912455614601)) (lf 7449976937) (lf 10939269166)) (node (node (lf 1368103) (lf 1130533261996294212) (lf 1368103) (lf 1368103)) (node (lf 64327403610181) (lf 8707800060372300988486) (lf 64327403610181) (lf 64327403610181)) (lf 141304358887647) (lf 1144031964036055126))) (node (node (node (lf 2483134469) (lf 918834384642424876) (lf 2483134469) (lf 2483134469)) (node (lf 12416639157) (lf 1153003977374351372) (lf 12416639157) (lf 12416639157)) (lf 17114603743) (lf 3178841)) (node (node (lf 3154239495) (lf 9371846809433940754486) (lf 3154239495) (lf 3154239495)) (node (lf 1663171) (lf 8781541974282720559126) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 954852741401444376)) (node (node (lf 13745439023113) (lf 1130512368188047382) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535388872717) (lf 135255500439656) (lf 44535388872717) (lf 44535388872717)) (lf 13724904574675183108148) (lf 1144013269854871604)) (node (node (lf 1515657) (lf 138005219033176) (lf 1515657) (lf 1515657)) (node (lf 9003002017000365523092) (lf 1153055658985029712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217) (lf 918817891967942680))) (node (node (node (lf 1543626759) (lf 1144026463994478636) (lf 1543626759) (lf 1543626759)) (node (lf 1548459) (lf 9530179598) (lf 1548459) (lf 1548459)) (lf 827459) (lf 3211625)) (node (node (lf 7748434236364146507923) (lf 1008922871206674496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 118210990497927) (lf 101166076067876) (lf 118210990497927) (lf 118210990497927)) (lf 1908965) (lf 89620667170844)) (node (node (lf 101165338640532) (lf 2056280) (lf 101165338640532) (lf 101165338640532)) (node (lf 7449747527) (lf 8707800042780114944038) (lf 7449747527) (lf 7449747527)) (lf 17114783959) (lf 116553870237760)) (node (node (lf 3691421747) (lf 6124994647185017716744) (lf 3691421747) (lf 3691421747)) (lf 1108007568553853078) (lf 3522847) (lf 7896125281440327368728))) (node (node (node (lf 9740205143286557491204) (lf 117653516058670) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094074909) (lf 101165002326036) (lf 4094074909) (lf 4094074909)) (lf 1925283) (lf 3187075)) (node (node (lf 99516071190661) (lf 1130504670667014152) (lf 99516071190661) (lf 99516071190661)) (node (lf 48933166964745) (lf 130854232637496) (lf 48933166964745) (lf 48933166964745)) (lf 130307833233612) (lf 1144000075715338268)) (node (node (lf 8117414155484147122316) (lf 1130538757541249062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6510223437) (lf 8707755023276515573828) (lf 6510223437) (lf 6510223437)) (lf 140753999134904) (lf 954875276826345539)) (node (node (lf 101716973625493) (lf 7305658325498614562824) (lf 101716973625493) (lf 101716973625493)) (lf 1827037) (lf 3522863) (lf 7379508363183486566428)))) (node (node (node (node (lf 1204363) (lf 98959536537644) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 8707800026287440527368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820701) (lf 3162439)) (node (node (lf 42334217805837) (lf 7896107282434980642868) (lf 42334217805837) (lf 42334217805837)) (node (lf 1441187619047702584) (lf 114359276273686) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676901) (lf 878287699444989976)) (node (node (lf 118207768879251) (lf 137998239465486) (lf 118207768879251) (lf 118207768879251)) (node (lf 128106595131529) (lf 127557308317776) (lf 128106595131529) (lf 128106595131529)) (lf 202317522370664) (lf 819754099167117364)) (node (node (lf 1368229) (lf 1130531063107223622) (lf 1368229) (lf 1368229)) (node (lf 102762974726248130400632900) (lf 1062958370959065158) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249067233) (lf 702645107840745496))) (node (node (node (lf 4630814725) (lf 116553870213164) (lf 4630814725) (lf 4630814725)) (node (lf 12416622745) (lf 1153011673955860492) (lf 12416622745) (lf 12416622745)) (lf 1585320401323098192) (lf 3440987)) (node (node (lf 9597722761) (lf 8265105215404137693238) (lf 9597722761) (lf 9597722761)) (node (lf 97926681115941660810297348) (lf 8781587010278994346006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831) (lf 963853888912908312)) (node (node (lf 48929945346057) (lf 1130534358420930582) (lf 48929945346057) (lf 48929945346057)) (node (lf 114912724082885) (lf 17181802604) (lf 114912724082885) (lf 114912724082885)) (lf 16443547829) (lf 954863182198366262)) (node (node (lf 3154485291) (lf 1130537662458789992) (lf 3154485291) (lf 3154485291)) (node (lf 65426915254343) (lf 140753863868504) (lf 65426915254343) (lf 65426915254343)) (lf 3424537) (lf 810731500105793560))) (node (node (node (lf 4765048839) (lf 98960341893166) (lf 4765048839) (lf 4765048839)) (node (lf 1564827) (lf 6789149494732342476814) (lf 1564827) (lf 1564827)) (lf 942147) (lf 3375473)) (node (node (lf 46732801155093) (lf 8265060189303468556360) (lf 46732801155093) (lf 46732801155093)) (node (lf 1035937878814244998) (lf 129753378816036) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7315742795) (lf 900827138327379996)) (node (node (lf 1286299) (lf 16846274670) (lf 1286299) (lf 1286299)) (node (lf 7449665551) (lf 8707746009480191049784) (lf 7449665551) (lf 7449665551)) (lf 9372058511608756486326) (lf 123158389325888)) (node (node (lf 16308953267) (lf 1153003977105915912) (lf 16308953267) (lf 16308953267)) (lf 48934106603545) (lf 3326245) (lf 9371954879332323426328))) (node (node (node (lf 1188989885655097348) (lf 1008916274136809518) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 499741) (lf 127553281785876) (lf 499741) (lf 499741)) (lf 1876069) (lf 3416479)) (node (node (lf 117110136348821) (lf 1130512367248523272) (lf 117110136348821) (lf 117110136348821)) (node (lf 44535120437257) (lf 114362363281476) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 98960543219756)) (node (node (lf 303139) (lf 1130512370469748792) (lf 303139) (lf 303139)) (node (lf 15101206729) (lf 1153030369411907652) (lf 15101206729) (lf 15101206729)) (lf 2089211) (lf 1008918477656555596)) (node (node (lf 6936804533563976614036) (lf 7674674271766769500168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1810587) (lf 3211577) (lf 900805692213428252))))) (node (node (node (node (node (lf 548883) (lf 1144000075715313692) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 882780299661443080) (lf 1499191) (lf 1499191)) (lf 1728715) (lf 3506491)) (node (node (lf 10268778629) (lf 1144030862041055278) (lf 10268778629) (lf 10268778629)) (node (lf 532543) (lf 17181081620) (lf 532543) (lf 532543)) (lf 7315693637) (lf 3359103)) (node (node (lf 7822230218758660702340) (lf 1130533257969762312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 48933703852041) (lf 135253084520516) (lf 48933703852041) (lf 48933703852041)) (lf 8523735087) (lf 109964249595948)) (node (node (lf 1368227) (lf 1130537659237564472) (lf 1368227) (lf 1368227)) (node (lf 14295916691) (lf 1044942872669519940) (lf 14295916691) (lf 14295916691)) (lf 208914457788476) (lf 963886874261880899))) (node (node (node (lf 7158066364012550996100) (lf 117653515911212) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737953558581) (lf 1098953083654438920) (lf 35737953558581) (lf 35737953558581)) (lf 15101305037) (lf 3490125)) (node (node (lf 13758472325) (lf 9371954894725486215220) (lf 13758472325) (lf 13758472325)) (node (lf 1597507) (lf 8707601875600417259542) (lf 1597507) (lf 1597507)) (lf 7449944167) (lf 878301993096364056)) (node (node (lf 819738705199775878) (lf 137998642118676) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1044949476249731208) (lf 15570108504) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986896947) (lf 954862087988478004)) (node (node (lf 1368201) (lf 140754334302278) (lf 1368201) (lf 1368201)) (node (lf 134705007206597) (lf 1044949469739286608) (lf 134705007206597) (lf 134705007206597)) (lf 3449251) (lf 83565971079192))) (node (node (node (lf 11074183301) (lf 954873077803057196) (lf 11074183301) (lf 11074183301)) (node (lf 499755) (lf 6124994650483552600078) (lf 499755) (lf 499755)) (lf 141302345474257) (lf 3408225)) (node (node (lf 1712269) (lf 1008916274136809536) (lf 1712269) (lf 1712269)) (node (lf 8412634141899923931268) (lf 1071939182068957206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 1143997876692082712)) (node (node (lf 48932092846089) (lf 11007123492) (lf 48932092846089) (lf 48932092846089)) (node (lf 8707854109071898132676) (lf 1153029267752779812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13798732086116386390102) (lf 1144021519950659638)) (node (node (lf 11068532865973856059428) (lf 1130538762373087342) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 12618104419557713788950) (lf 3490077) (lf 900803493190172696))) (node (node (node (lf 11208351879) (lf 918834384642424878) (lf 11208351879) (lf 11208351879)) (node (lf 9224227824150015983770) (lf 891790797451083790) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1876131) (lf 3195253)) (node (node (lf 117108257235091) (lf 7896161338824648720460) (lf 117108257235091) (lf 117108257235091)) (node (lf 48933166964805) (lf 135251071254566) (lf 48933166964805) (lf 48933166964805)) (lf 1941613) (lf 963859940924637212)) (node (node (lf 1279072875734867988) (lf 1130512369261789222) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 5436448841) (lf 8707800052675719594040) (lf 5436448841) (lf 5436448841)) (lf 16577798329) (lf 954873077803057219)) (node (node (lf 33538930286629) (lf 127552476479496) (lf 33538930286629) (lf 33538930286629)) (lf 53332287332377) (lf 3375405) (lf 918820090991181852)))) (node (node (node (node (lf 1204357) (lf 8265042150715703230492) (lf 1204357) (lf 1204357)) (node (lf 65424767508503) (lf 7674737322161552801800) (lf 65424767508503) (lf 65424767508503)) (lf 1810525) (lf 3440961)) (node (node (lf 1646729) (lf 819754092523339828) (lf 1646729) (lf 1646729)) (node (lf 8523341879) (lf 140747421188116) (lf 8523341879) (lf 8523341879)) (lf 6778560549) (lf 3473791)) (node (node (lf 3691192343) (lf 140747891343368) (lf 3691192343) (lf 3691192343)) (node (lf 128106595147973) (lf 127556637229126) (lf 128106595147973) (lf 128106595147973)) (lf 17047609578) (lf 123151745310764)) (node (node (lf 10773348927598900822020) (lf 107762542116932) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 64327135158341) (lf 1153055658179723332) (lf 64327135158341) (lf 64327135158341)) (lf 210015244697662) (lf 1144030864524427348))) (node (node (node (lf 2483101701) (lf 900818886352863276) (lf 2483101701) (lf 2483101701)) (node (lf 1405154423445291032) (lf 8781713103371979554824) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14832738461) (lf 3424597)) (node (node (lf 1171471) (lf 1008906378532094006) (lf 1171471) (lf 1171471)) (node (lf 680003) (lf 8707691947592964833302) (lf 680003) (lf 680003)) (lf 7449927719) (lf 900803493190197272)) (node (node (lf 963870386017198214) (lf 1130494776001740822) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 15772246155) (lf 16509747288) (lf 15772246155) (lf 15772246155)) (lf 9224480056519836713138) (lf 1008905279020490804)) (node (node (lf 1351817) (lf 138004279394392) (lf 1351817) (lf 1351817)) (node (lf 990909030104334484) (lf 8707908152260916215888) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178761) (lf 1143997876691894296))) (node (node (node (lf 1543577607) (lf 954875276826345516) (lf 1543577607) (lf 1543577607)) (node (lf 1414164371881738282) (lf 9076473702282449567758) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 140752589668560) (lf 3195235)) (node (node (lf 10134659219) (lf 1008918473160097856) (lf 10134659219) (lf 10134659219)) (node (lf 5839069255) (lf 8781713111068560949270) (lf 5839069255) (lf 5839069255)) (lf 1621353597059760200) (lf 878300893853155356)) (node (node (lf 101715094446217) (lf 13288824902) (lf 101715094446217) (lf 101715094446217)) (node (lf 8707854107422429315212) (lf 7305793449980110340134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13798732086115580952630) (lf 112155286855744)) (node (node (lf 11142328850567594852366) (lf 81372987424776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 999917328870719638) (lf 3440927) (lf 1143997876692058136))) (node (node (node (lf 13356032135) (lf 109955995140142) (lf 13356032135) (lf 13356032135)) (node (lf 4362575901) (lf 82473304375316) (lf 4362575901) (lf 4362575901)) (lf 1892515) (lf 3277175)) (node (node (lf 86321931657349) (lf 1130484879457419272) (lf 86321931657349) (lf 86321931657349)) (node (lf 57729796874311) (lf 114361557975096) (lf 57729796874311) (lf 57729796874311)) (lf 7315497005) (lf 1008892084880957468)) (node (node (lf 990878240020267148) (lf 1130533259983028262) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 663625) (lf 7674737355146901635140) (lf 663625) (lf 663625)) (lf 17248886969) (lf 1008916280780783688)) (node (node (lf 64325524299813) (lf 17180983304) (lf 64325524299813) (lf 64325524299813)) (lf 12691792317210438467608) (lf 3408175) (lf 1008892084880785436)))) (node (node (node (node (lf 1204359) (lf 7896161312436369653788) (lf 1204359) (lf 1204359)) (node (lf 101717107859607) (lf 1153030365385375752) (lf 101717107859607) (lf 101717107859607)) (lf 6510321693) (lf 3547567)) (node (node (lf 7453250302387237781643) (lf 954862082686713908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17114325175) (lf 101165136543766) (lf 17114325175) (lf 17114325175)) (lf 15638241445) (lf 139651063988259)) (node (node (lf 5838921751) (lf 1130537656284774412) (lf 5838921751) (lf 5838921751)) (node (lf 128106595147913) (lf 135253218738246) (lf 128106595147913) (lf 128106595147913)) (lf 7449976913) (lf 123156241842222)) (node (node (lf 10847144907794593103878) (lf 1130538759554515012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933972254741) (lf 9076734941847163109446) (lf 48933972254741) (lf 48933972254741)) (lf 9445881521099734106334) (lf 1144031961552699459))) (node (node (node (lf 4630618117) (lf 963870381587218476) (lf 4630618117) (lf 4630618117)) (node (lf 12416639129) (lf 108861046964236) (lf 12416639129) (lf 12416639129)) (lf 17114587351) (lf 3293529)) (node (node (lf 122887) (lf 7896125297933001785398) (lf 122887) (lf 122887)) (node (lf 1728707) (lf 1153030366324899862) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 954846689523949592)) (node (node (lf 31337759301653) (lf 137998776336406) (lf 31337759301653) (lf 31337759301653)) (node (lf 59928551661581) (lf 130857722298476) (lf 59928551661581) (lf 59928551661581)) (lf 16443662549) (lf 107214598045750)) (node (node (lf 1908921) (lf 17181139032) (lf 1908921) (lf 1908921)) (node (lf 1098999269653250196) (lf 1062977062656868440) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765) (lf 963853888912736280))) (node (node (node (lf 2617368583) (lf 963886874261880876) (lf 2617368583) (lf 2617368583)) (node (lf 2056381) (lf 129751902421006) (lf 2056381) (lf 2056381)) (lf 827427) (lf 3309929)) (node (node (lf 1220629) (lf 1144031961552699456) (lf 1220629) (lf 1220629)) (node (lf 127007083520135) (lf 108862657576996) (lf 127007083520135) (lf 127007083520135)) (lf 1908937) (lf 85766403784732)) (node (node (lf 828746454143238280) (lf 16846225512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5436399631) (lf 1153035864956862502) (lf 5436399631) (lf 5436399631)) (lf 17114783927) (lf 117653516083264)) (node (node (lf 12282405043) (lf 7305586267904576503816) (lf 12282405043) (lf 12282405043)) (lf 9076798001593970114710) (lf 3178789) (lf 8265060162915189489688))) (node (node (node (lf 1188989884648439812) (lf 123151745286190) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 499765) (lf 108861583835156) (lf 499765) (lf 499765)) (lf 1990851) (lf 3219847)) (node (node (lf 117108257235077) (lf 882790748243132424) (lf 117108257235077) (lf 117108257235077)) (node (lf 57729259986953) (lf 135252279214136) (lf 57729259986953) (lf 57729259986953)) (lf 15906717900) (lf 1144021518205829148)) (node (node (lf 19193643030) (lf 140748629696550) (lf 19193643030) (lf 19193643030)) (node (lf 123709085556937) (lf 8781541999571487998020) (lf 123709085556937) (lf 123709085556937)) (lf 135256306679992) (lf 954875284275494988)) (node (node (lf 134702591025301) (lf 8707610875103090622472) (lf 134702591025301) (lf 134702591025301)) (lf 1810643) (lf 3408183) (lf 9371756723147742019612)))) (node (node (node (node (lf 1335435) (lf 100059182383148) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651925142) (lf 1153035862943596552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761933) (lf 3293511)) (node (node (lf 9887797121270128132100) (lf 9371846808334429126708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1441187619047702584) (lf 10067050518) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547845) (lf 89620398571544)) (node (node (lf 100615582834823) (lf 140754333843470) (lf 100615582834823) (lf 100615582834823)) (node (lf 1044949476249747652) (lf 129756331606096) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 202317522370640) (lf 98966985769012)) (node (node (lf 12416508069) (lf 1130533262130511942) (lf 12416508069) (lf 12416508069)) (node (lf 102762089264516544363790356) (lf 140750776631366) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17249059040) (lf 702645109048705048))) (node (node (node (lf 10000343173) (lf 117653516058668) (lf 10000343173) (lf 10000343173)) (node (lf 1515701) (lf 1153012773467504652) (lf 1515701) (lf 1515701)) (lf 193520556802136) (lf 3490139)) (node (node (lf 1171597) (lf 9371909859828724056118) (lf 1171597) (lf 1171597)) (node (lf 117111747322053) (lf 9076734915458884042774) (lf 117111747322053) (lf 117111747322053)) (lf 16577847527) (lf 963877532842246168)) (node (node (lf 48932092846103) (lf 1130537656955863062) (lf 48932092846103) (lf 48932092846103)) (node (lf 121510062301381) (lf 135255903092846) (lf 121510062301381) (lf 121510062301381)) (lf 16443416757) (lf 963870386754863158)) (node (node (lf 7181017131) (lf 1130538761970434152) (lf 7181017131) (lf 7181017131)) (node (lf 48934106488855) (lf 9003083094431732973676) (lf 48934106488855) (lf 48934106488855)) (lf 3375389) (lf 7527082313574408159256))) (node (node (node (lf 9597689991) (lf 918833285130780718) (lf 9597689991) (lf 9597689991)) (node (lf 2056383) (lf 9076545759876487626766) (lf 2056383) (lf 2056383)) (lf 106994141370981130044981282) (lf 3408241)) (node (node (lf 46731190509573) (lf 9371864833728054919240) (lf 46731190509573) (lf 46731190509573)) (node (lf 8486466154191170060422) (lf 135250937036836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040960235) (lf 918820090991370268)) (node (node (lf 1269907) (lf 140748495478820) (lf 1269907) (lf 1269907)) (node (lf 1504262754050588742) (lf 1153029269094957112) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 17249001717) (lf 139648916504640)) (node (node (lf 8929043885775664726162) (lf 101164197019656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53332287348809) (lf 3162407) (lf 85764994334748))) (node (node (node (lf 10268778631) (lf 1144024264971190318) (lf 10268778631) (lf 10268778631)) (node (lf 12685058205) (lf 129752305074196) (lf 12685058205) (lf 12685058205)) (lf 7315726437) (lf 3441021)) (node (node (lf 117110136283269) (lf 1130517864806744072) (lf 117110136283269) (lf 117110136283269)) (node (lf 57730333745221) (lf 13154058308) (lf 57730333745221) (lf 57730333745221)) (lf 909419) (lf 107214463729708)) (node (node (lf 319523) (lf 138001058037816) (lf 319523) (lf 319523)) (node (lf 123159329734856) (lf 936856480538820676) (lf 123159329734856) (lf 123159329734856)) (lf 2056435) (lf 1008918473160097859)) (node (node (lf 9002857885867424759972) (lf 8707691939896383438856) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827027) (lf 3277113) (lf 918820090991345692))))))
set_option maxRecDepth 524288 in
private def p18151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30aa2efc4ab0bbe30f464a4ccd89363332303c64b0c0d18260f081068bcb18242f2461d87ee0f322efc17f0556177c30e819905a6081c1dc812c981f00ec6378c0f196933b627a8c819902133a65ac2a9090632d2263c051099e131c6754c1b98060a6a339c2ab0ce50ea60378c1a874b0ea41d242bd85520af2668c17f033108660bf84ad19a1066e03581870432066a675c02d028601e2339c3bf05a518ce1f986330ce618f2674c069183d16d62408c94898f131c2da4ce7856601b41e582de995301646544ce588560ec2671c4bb05bb0acc03182dc8cef0144259867698db083463684f499c3007405d46018d1218041274cdf840e04aa65fc3bf197d1246248807c88e311c42864cbf855612d465f8cdd8416331266dc2b309760c5c16e467789ea148c2a686770bc90ede2ac822087670ecc1fb83b6998701746614cd98ab20f4a164c2b1059132fe65f82d299af10b40b74cd588c614322dcc6750b71334e107854c88af115c2298cd184160662666c2b1008a3332661ccc3197e13d60bf84f4999f0aac1098cb3198a32fe65f861e999b0d141634ccb8246056233bc6090ce1193e33b864f08bd1996332866b8cea19aa646c17f00a213d62598c8c80fb137c27a407b80f6000403e4cc9855200c415e4c8389be143230cc5c10b99153e64186188a97153c22c854a998f00c463e4cc582fe12d40cc4cc3855612c41de82d29983195c26741f783ee041a65fc6430bc532f62008346997711fc2674c0b897e302c2ae4cb998ea194a63ec2a909160e5415e43d585660c4463e43d387a60ffc1ea4c2380de308a65bc38307a132d61cb82bc97cf0ac45f34003809e046400180789957084c6554cb389620f0c16945b3992a014c32b80790447190c2d9422184420964111403982fa00e2655c17f195532c6007800b024d32be0058128995b05fc0cb8c8700f132ae256805903310b6615982d8995305fc06681370416066408c85e10b77196c2dd420580d20b72101c20504a6080a653c58f194b2f3c0bb4ca3884a32862198448993f03cc21683b0993b0ddc27d4c9b88be151c32786770cd904be0978a7502862bc2097c141028e29ea095c12f002e04aa634c28718d1326664c8a7b15e204dc54f4c99993229d409f8a6e9933051409c8a9689f7109422444f789f6118c27b4c978d0217ae33185ea992b12ac2674c93837a073a648c4a303250e961d2840c8cf7073c33d867d0bdd323e06781288cb3126c1a284fa898f182432c4451893630320c6c17d006a07140c6419b898e066a227c45107ea113a2fcc68d0ce617e20b9c15d02e50e161c2852e8ccf19dc3334c8d841a0662334c2ab00ba0b4a2edc5db0cb619a2645c049020532260c384c308f5321e5f185ae990b01dc2ecc5d9190719dc2d84c8197c6194a63fc61d0cea16ba317c6730c5d31f602082c88a5711ec2bf852b081931ee142829c8b4b19ec2d28c798c8e10fa63bc2710b050aee15482ba98eb19d430e4c7382fa0632638c2770b0500e60f484850072063a637c48305fe133a636c22f0bbe19d42fd4c6b819e040a634cc5b087d319e21582bf06913196146810f02ed318e14880b902f131861428c4298bf09ec277858698bb110462dc2a118b31924325861298af10441f2843a98ab107c2748bdc98a7169c2e7410b887e0e640b34105820a003c0854c5180920b12170c06d05c1313e2208591189b2f3432245bd8ce616f2170c2b30796131417043a7890a06321d1c3a3074e1032625c42b0699312629f8576988f075c10e4c458092041a621c2710541310661985fc987f00740944c3d8cea194a2cdc57d0b3517fe32d85fe98770e0c2064c39861e177261bc4cf1866195261ac4a300960b1a619c6770bb130c618985dd897630aa2d1c04703f6041a0b0c5a30bb9025e0b08096985f0acc16d4c2b85660b72611c2b31855172e61185ca97c316a42e8462b97c218aa616c4df0a1130ae26482dc9853061c0cd4c27819e049a612c3770891308e344864481f703ec075802681cf039c07b802682e310b40b84c2188560eba60fc2b305c13076609844098370acc26482e09833061c264819a982f109c1bb8348982b19dc30c45a98b5218aa2f4c67d0bd1304e5ed86468b4f169c3194c11899e303e30c86770ca9303626f84f28cbb197428f4c0b88e21422343c5ab0d05197634386890cb919862d4866097ef09e45fb4c09979a19e22c6c5010b19301e1448501180b0a7c2e38590979714045e54c038c1a170633e85c098032fcc14e4bff856a0adc2064bfd81ae14c41d84bfb8566130403682dc97f313ac0e44bf7884613ac2c34bf58846059a5f9cbdb0c192fc613f80f105492fbe0b9816f04fe041a5f6c23702b12fae211858497d303e40ad4be7893e0b225f2c5d717c719d42ef451181722f8a287c50f08d214425f1c50514b1185614e85ad8b5a18522fac5ad0be92f86331868e810b08dc042811f02b117c633185f08bdb1a242f64bdf87060ec25eec51f0b0e197c5edc67d0cf52f66150817917af182c5eac6890b952f4e2808bd1852a16440bc8bcf8d22174e32585d2979b1a243434bcb8512164415085c78d0e1a2430545ab8b56171a5e4c371088105c60ae80f302e10a960ae817085470a9412282a2978f105c1378166978b0a1c0bb4bc38122056a5e0c32b068d) (ReplayFast.packedGroup 6 0x18462f586109bcb04f41df8d569baf126c020831b1bad378e01580769bc331645e44dc7846a08024ccc0471b8d262e4c582eb060226624c5c98b05ea263a6efc49b068201f26eec05305a5376e24d8dd69bb312a42674dd786820b1a6eac0531ba7051c03c409f8126027a6e8c287053d373e2aa83cc9b9b014c2558483198201da6e5c09d02d1055e07c823d02ad372624d84990759347e20b8d6281ff03fc68f4dc783f636f26e2c327064212ec60f4dc38b9610fa6e0c42908950e861c083dd0741367e14a8d9e9b7f09b46cb4dbd8942064a6ddc555086e16626dcc0f3198905b613f816c9b6f36544644db5870218e26d9cd7d0b0d369e2ad8da69b6303cc1d74daf89d6189a6d6c36b0c4d2fc62148bf08b8f171c2c74dab815205ba0e7c1bd0172073a6c8cd910cfd36a628185909b4f048c10f4591852a16426d2c4350895368e0f1860082db03c40b64da1852206f42828329017217d60e785f506c535b606b8d6c984f107c2c34217842e01ac6134d9f979e05ea2f3c6010bce071a6c1c2951b0536762f981ce985f0a4405c850506520dac6174d9b8aae16622f9c5d30be536662128d5a9b2f06f40e44d95886a16742254c5f883e317a19dc3290675364e045823d02b5189e14486269b07161c6c186789b2318bc1d04d8f8512163a6c6c2770a6616126c5c679179a36126c4c06d02b1361e1bd84270891361614a8d709b072f346b84d81869235fe24d82c89afb18143414d7b97e6161a313c5010cb917e627485828a8b13a419483398b0e189c19c42158a8a08542fc858e9af30ca419c4d7789d20ce26bac49f058d35ce21a84489ae314042c84d6f81e208026b6c531040135ae1948362869b33b41a64d6981ae080a21dc6830c7e10ea6b3c0b902f535960368c268cbb19742c84c97992e071a315c4c505b10d7e315835e985f30bc1b14d6381b2059a0b5c09902d5358607e82a49abf15142c74d5d87fe0eb26adc43308953566212844a985f2f840bd45f58bea18b2313c6270d052aa6214817293eb01b461749d5955227d402e805b13a927d655489f500b2275a554c04f00a2014c5544d5780a20bd425a807918fe0b4a66ec14b191d0c5e18b8cdc9aab34b40f58c409aa7013403940d181a2009a6a8c4b5032d3386111807a996701946708130849f121401785b10b5e30cc5f183a7031e32cc13981bd095a01446598cd103aa0a2c0e785f1049d33ae0348c3c996b00b4675854f196933de1cd8cf69a9f00c42d94d4d8446195c6a5c4ad099d35262568c6e88e30ee416c446b88d611c26a3c3031a01351630582a09a6f128c69b4d438bb2063a304c48f0c1114a629481de9a8301141624d3f8946012c1654d3d806201e269dc02b009a01da69cc0cf03ea041a69bc04b059133061118cc084c30c341304d35826a01e2699c495063209825f3c04917cd098602282609a531254694406f80de30e2696c1eb1a5934c603685dc9a5f123c15d431389760c4a696c48d031d0cd624783349a57075c10f4c41988208ba257c4af032d321e2578051039601dc643819686270c4c1024d29861e0b1a693c0090b6e027a692c0590416334268dcd1b0ca9348e1fa83d09a43047406a461b87fe11220b0c03d091e34840f4861b02c2063a690c3970579347e29f83b29a3b12b461bc039090a30da68dcc33031d336e0318cda99fb082c67e4d1984fe345e21782a48c1300f415e818f071a18222fbc5a10bee08521a8c05119d50d2e1a583f906a119ce02d86729a2b14fc29e82ca9a270eac1654d1188d213c2687c563089d343629f83ac9a1712dc6414d09852e099a683c5c1178d341612a81728433016410c4d03847204aa680c483099d33fe103819899fb120c0cc4cfb982a19546374cf98902133a67bc48b057933d61d78407069133b6200844897cf0eac5f34cdd80c619da66bc32d012d0cd619a82ba999f01840944cbf97aa05da659c4ad032d32b624d82c698db02840134bf9885209fc0b94bef8b3a113a344c42902dd19f621a859d084e113233bc4bb05bd042e20b810a8ceb014465645b385ee16ca337c15d17dd198e2568cec8cb70144636465180ba32fa325c27b17f1098615882608b6b0bcc2da4649841a19da22bc05908ad190e02e8cce8c830aac659461780ba33721d3c17d074d063e0be818e85a70aac169419782fe065a2eac6170ba9172630b85c88c0b192c302463f8c961922313c64b0c4d18de32186368c3f190c30f46258cc61892301c67d0c05168633e85a08c4719f431146398d1218e231ec65b0cdd002633a800888bf194422f43f38c820fca31dc63d07e518e631c83f28c0b18fc1f946038c760fca127c605049d1686301824e801316840044cc582ba335a648c05d19890816159820498a3061464843858afe0e120c6c4890319057e1588c5081ab057c06a452f8afe14ba2cbc57d0b2d16662be859882db05740b6416f82ba05ba0bac15d02e9064e0c28192858b0ac416242cb85620b2a272c58109c90b7e15982de83bf06240ef4beb84fa2faa163c2b1058d339e2628ce6983301bc60c4c35856230d2130c343058d096e130825b043933ce1c183cc981f0bfc6074199895a05fc640819883e707cc13341f7819e07da678c063183d181e1f9824f0c0e18fa65ac2ff19690b6e15983b905b533be0318c3d8982)) (q (ReplayFast.packedGroup 6 0x105471a4d1f84fe371a13ac2751a3d177e02e85de9b6709c46d94d0d80ca323a60ec2791c2d0a3e20a8c1c81ff0a3c43140d18a7e3a5c07f8d0d01a20eca771c289050a0a0c43642fb940e0bec5104ee183fe2f9c0fe4cd9824633623b6cedf0eda0f643b44e4384e2390a729c2411ca53b7e1ef83e50f11076607281d89dbb1a1c62f4edb850e382276cc6470881139602282c689370d1424d41c18382139216fc46105bd3b5e12c825103fd3b56078815a989f0a24627417584fe05d2769c3370ec93b461818b7e9d9f09bc0b44e799cf22e1c1758b9a9d9b39e450382e9142139e617b830316e10e2e1388e7883b30e2c0ec4ecb8926125c0ff4ec9892a0b2273bc2891ced0d1e21783469d8f04346e14ec5858e004423d4d21814e009a0ecc1d91a4134462308d109d8709442cd4e2d97222e9c17b8a188937126c7164dc39b8605da684c57d03ae342202cc0591be939de1388e771cb138060548e009d830a1c75fc4410b9605e275ec63f08853a6e13d88208a6f14dc74d45c5813a13b42e24ebb9d0e1a3a604c0e702b51f6e60485868f8b1f6c3e24e05885a3812614c06b18513ae66288193093a0d1a3edc10f0fb514b621683ae83bf14b40ef4eb784860562055c42f01de02aa750cbf318f5085608b821482df036475040ab815605ba75ac60b1d672f3474a4eb184e2161a295c4c50a553abe5ed8c26981b2f6c2c181c78bd216840f281c68a17303426f850a9d5b06f413d85e90b42078c7244e3789d238da751cbd71d3d2fd67518bf49d57155465b4c0585123012754c46f08ea1422750c0dd10311a4e13b8c268c2b3a843438cf683a709f40e9424d845a306c6b141d38d161a4c1c28614832b09340e981948a1711842854ea78472087272bc2971cad3a9625d847a9b972f2c44645c59b2e17146e5438584fa3a920cac21d032a073210ac28f042907760ee853707093a962e08bdb17ea07b45f54ea383e22faa750c275083a03840b34e9f85060a7a710c28d1c413a762e081669d3714ec23d4589884609f42c48d609d3310041a44e97856e0ac41d64e95851235c2749c26d038d3a4600581029d1f0a540bb4e8d8a021e6a745c501166d35a62988d689d130e0c610c2bf1841126624c84f29d0f198428e4e85893a13ca741c38308560afc1d64e8188562f7a61dc42b187518463088e7f84da0a8273ec185031207fa3bec77d0f02009a6cdc2971b3539ee0de8e70839317140e44e7985120a8273bcbf3054139d65f98bea86670ccc6974e7388560d1a738c50519e116262e485889cdb10747364e6f883a09bc736c0db02cd329e23684730a11297614a81d7043a39a42a1810d194d291e13e8bf4841f29741078a468a730e242a8853903b5329614a8ca50b2139ae2808b409cd3075c10d4d6d813235b22c4c6850b11399e03081269adb16ac6b0458f8b1e35b43454e65827628aa731c1d70aae0872730c4d7037505d621681749cbf0a0c115829e9cbb09bc5e54e5b8bb614d272cc2710b09395e2ad859a9cab04340bb4e538a7e03e410146118c2236fa728c2871c8e0a82727c3f7080e0d3a719c1891c6539363438d609c9709c45e54e4989d606f40e34e3f9c7e2fd2723cbd702ed39161c18c9e989702646254e4397b6161a720c42304fa39040b344d389a614f42bb418b83a6062c0fe4e418d0e2faa2e2c5eb0b8938fe60182a09c0f0e047034e3d98c238ee3058cd597aa318a45ec46119a91f6e08b87da8f8b1f1408888bc9c73106c2c3452f82262a5a0edc1db0a5d38de27588529c6b107c21188149c67076401345738a7a15ca6cec42b057e387c1d64cf198c60a446ce404199e2002c0208c1f064938c6142828310d538be6f38c649c5b01141654cf1864e33c418f417581fa05d2715c271184d38a61418c009c4f2fac06b853107652f965f28cd09c4b0a1c0bc4e238b5a0a82320c27f0c81388608b81769c3f101c1a34c2789d2309a70ec4d70af5386e14382a09c3309fc1524dff85d237fa6e9c0511ba5375617a8dd4996b0bfc65a4dc78a7e371a709c42d1c2537662408dd89b4f0a5c6d34e05870636c26b7c27f1add358e13a8d6286a30c2c1a84335806a0cd26c6c2791b95357e1478d5e9ac309f47024d2f807a34ba6a8c05d1aa133de20d8d8c998f0c04663403b807633da10bc14d042d33760308cdc8c8310b46b0405b80b61902638cc0118e1338e24f8ce298a3012c6284c4d9b0a31345e44dcb8842372a70bc4211836372a6e3c1d701fa371a6b6c27d084617045ed81671ada2faa2ccc435052e166270acbd5179a05dc107858e9c2703f4708c53f0761383e0548db89c1b043c5e2421f8aae087a705c417087d382608881769c0f0ca420c83f29c0b108c0b44a4d877a2932701c5550ae9380621781729bff00c424185b30956120c64a80310caa194c60a8c75057a0f746ee4d13805e12142d94609982a30cc3044ce38092344a18ec31d19c537f601e848f057937ee26f8df989821422615c00b185537de28485550c5537d6105819892a7019405d494f9296254c173894e9bb704c40aa4c73807a123c63943198632376a6f9c483057537c61868df0983b30742c34df1868230d26f7c235048204aa202c4c319050ff620283fd089137b623484f2990b32146394deb801602ea6f4c42304fa161a6f3cbd7053d) (ReplayFast.packedGroup 6 0x100c1fd8185046225b44978975009e04ec262852b0aa212844b2897304c625ac12f85b0846308c426289bf1282086409d85e3044601ec18589b484c70c0c69e423180a20acc2c0857f030a154423d847d094208c413184ad00a237d42678933127e24dc12f865484c708c449c8993137a04ec01880790b6226bc12fcc15198d08c61188993060226ba118c30b06062642001c1b104c6097c10d81af046215442b089d50996000c48288f319fa23e2001c4cb00061022265c57f0afa24e44a08935126612e42ae83b905a632e41e44003841604ec001861704322672001c57f0afa17842f185bb0446000c03c83b9006215744cb440992da24bc4b389650276120c6a74231835e06c4252823112da23cc497896705ee132c20485ae899704ec17b807a881331d4339896a846306bc0d88231097e26fc4868941134a0bdc10c813b19c2178a118c4a5035e27540d8826304be086c2658231041624d449e85670ca62f8c2828d508463100c20483cf094a33445f18653036208c425281af133a176467c89a70abe268a2ecc8fd0616266a118c4a519a22f8c32985e10bfe06c40d782310acf23c449c82f719f225142af893e846315f411882e30ca2159c43685011365159e28289b2846315f42ec8567121226ec09d82f70462171c45a45678afa140c45f85671169176643288690acf0efc4d782f7120515862b0890313360bac4c845618ac223e417a898c8ac30b9c18088fc8ab313141e5855c8aa316042bf81850562128c23d44b9895612b44b34459933a264c175890488af0dd4274828e8793120c1748c94867f0e542458534867b0ef4258854c862f0a1c62e4257817239ea0f6c4151d7d042e30686130b822f6c31f810b17d500a62b181ed005206ac574402980520b8c77d85670ac6095c5008b8d1dde28aa12bc5630052095c163cf011e06285a12bc5630ac23bec01481ed1e022e1412b831313de00c41808a6d177a2d646a981a30b622d2c6198d2c84af2e3c5a88a0d16fa068c1898b4714ca00bc6a985d91a5907b62b180291612158c2b08efb00520b1c171830105ce07b467381b9142d07b62b185611df600a4163830104ae07b40d989ee84af158c2b08efb0052095c16382e706022e945da8ef7146507b62b185611df600a416382e7072a0c5c5a48ab703d607b218bc5630ac23bec01482c7072a0c0418b81eb03da06e44ee43178ac60b8c25c82dd13e50b1e1718b8d177a06e47808a2b173e00c47778ce71592082c6aa81b11695095e1b281b9170900a62b182c700520c5c12b8b58862f0c5c176833d143e06ac5a9433d863a0c1c03789f8862f2d5c12bc1ab00de287a014c2c70ac600a459241ed827e0cfa014c5631662158c01482ed163100a616385610ac6116401481ed135626dc4af83070366243a0f6c5630ac20b1c12b845900520b8c673833d1df6135425c831d079228ac5a5813b030a34dc61a838d067e07b418b8a8e8793158c2b082c704ae116401482e319ce0cf477d84d5097204fc1e4830715b2061469b8c35071a0cfc0f68a8b062f0b6415883168793095c18e85630ac20b1c22c802905c6339c19e82b11df6135425c89f3030a34dc61a838d067e07b44e882d9062f15441e4831708f50cfe105822f0bf60cfc5f1845688b32ef45da8307063a28ca014cefb0ac60b1c1718ce7067a082c26a81eb091a0c7401482c9071a0cfc117813f1cc90cfe2fe85fb0cce2f8c22c433d95822b24183831d13b90c5e19583a4805300a40248f051aa9095e16382b105c63bec26a85670ac212e42b182570afe16044dc89cd135a11ec18382ed030a061c73e8911134e25844bc831719ce07ac2ac894504161c72163c2b105c6135425c856317320c4c19e82c70afe160448f8df708f63b144e48185030e0d044b08979138a07140e586fa858f0cf45cc82e319ce3bec2b08563058e272c4a189b7027e01bc4bb833f0372243a19fc20b005635540d8895e858f0b8c5cc82c717320b8c25c8c2a867b2e646998563067a01bc51f433d9a66158c5208efb05c62e646738a35027e24642b08a431236082c16380290096355451e42c78c5613542b084b905920b1c19f833d074a3bfa315c3c90c552e660dc8b990ac62cc417a8b189733158c4f74a1f943e2e645cf82f117592e6617a83071731287e5158a1f05da285a782cf05145605144e84f05828e05045474d259a4a2e645be82f9173d3c0e5be8301173d29b6536830114c92e165c28a0d14560be450f4b859e060c1c1808b849e072e3417e8bac9e033c0451582eb17193c0617382f5141934966928b8d05ca2eb2692c2cd05da34925a4cb4916953bfe5ef82d89967081c6594efd805e01da334c05100ed12d625a86689df7158c2b38af89a4b2e141738b9888b314d422c8d248bb7176c0c74ef9859e28425adcb6116b60c044fd4ef780c630c271fc2711c7d3bd62e086471791171e14485c707153bce2138d949de310941d64e91880e0fe41d64b5f802e3a42500ca01028e0c045af4a01941a2804173813f142e339c4ee4eef85d604ec5cf8ce715912d265a482e7168d31c613584eb18e13bb6087828d1b853bae2128bde9dd3291c773c61902ed3b9613884eb1af639fa738c4bb05b1398e05c8e709b2333dc2998d909c6b0a540bd4e17846a398a6d8c42d1b6137560178dd49b8f))) (q (q (ReplayFast.packedGroup 6 0x139c04c8588857b2f6c2e082b117d6291c29880d707320ecc3b442bb85660ac418382f516dd0996246803d0bb60cfa03bc04d061201da029c053005e32120a0ca8d02822da2130c27b09d610542c34037890e00da118c231164e2c6c1778b0c84bf097c54d83c1162d097e1df83bd154908c61188b1d05e62c2a118c30505da2c3a10cca5506ae2c6a0c9c27d180237a20bfc1470cb5016e67d8c7c806f00dc02d405780a600b40a08078809714043cc4003833a000a023c0471a7100ee24183031991000e0d68002805726642bb40038362255c0bf8003035e00ac01d88f311f2120c02588fd0326000402b88ed05c2243410682191a960b8c1188ceb121108660d7890d090612b42bf86550ca63054335821907721534481852305fe303c48582bd11de128416d421980da06bc1308c1e832706bc02588fd095a15fc2be81930ca62f8c27a8cd1121a081c2ac4193835e3524481404b835e0f2424182e900ba198c48684ad0afa194c5f18c7519a20b4c10383b9181624241ae835511da030c47f403b805605fc001810d007612ac02982f7129a00c42418dff079219543298c1517c631d466482bb05a610641c083290c76169c1e38c8d129100ee015817f0006061401d896500a2012c6468be30ca6064c1858990832712b465d85671329012e4c6857f0afa265c02583cb098a339c23e855d05c633fa01dc17f0006120c1818219081200ec60a8655099e352c25c82e112e900ee0bf82190606120c01d82230cae352c12f403b82fe0864181819304ca25cc01d892084cb014422c82628327120c018830319920e34001817f043210240c28047019e097c028819304c604cc083819112a21604205826508060fec159852b1369102618184830952133c32a8653182a2f8c646825f92e6331c4b542198606120c2bf84a1043212a426786550ca6195c60a8be304463324646838d0a8207ec490814100f50866250830309061604205857f04ca100c1fd818504be0acc23d852b094a133c32a8657182a088c664821905b70e340fd854084bf0c0c241803112ce352c32b82230326266a10cc975125a01440a0826280971604205826508060fec4cb898d056614aa015c17f0432097c025800305b6033c2388409005611fc2408567138500ae01582f71a9616cc32b8133028e088c2ef8d3b00ca2472025c2db0756012a204c17f04be125c204814712a9125e2a8847f0902245c4e183451a2110260bf821904be0b6c23882f70812352a238c2f712d6051c4cc89730b6a1026670865685b70b6c490802d0ace102216dc45905ee1544252857d05b611c417b802d124e2494661892d097e0d5449542db88b215442528497018e0b6a24bc2f70afa11c62d9867508fe141428785671381012e16684a3009613340d782cb1a6e0de41924459828e0504493440992d625bc0a3847f0b650b6e015802d1225097e10c81af02fe23cc0d7855112060bcc661890d097e097a10cc551035e086447e82618982097e1188908843305fc2a882b90ace08644b3899f00a211fc28a89a1097e097c4d242198aa2128c15885810816099420183fb030a14ac2608219138e145459d42198aa2130415c8219138225c423f805104bf198c185825e8433128c15c85150a3210244d48c8d04c2178c48a8223005626c40c9c30b1ba505fe0bf897b0aa2064c2688980832715f42b389830a2a143c4c2417f82fe25f40d88981035e23d46ff897e82ff16042bf8185056605fc4c084971d4905fe4b18185000606bc47a805103262624159817f0982261428a8567130505fe24184b3035e23d4154817f0b0215fc2be818508f612742508983130e351c29186550c9e136c289898483270acc2c0840b0afe099420183fb0afa339c1e584c50a560b8c2ae847d09aa081c0cc8980800706bc0d8800311ea258c4c0893100a212b40c9898904320b6c4bd8d010cae088c131813d12fd0b6e0d788f50362260410c84ad0b02102c132840307f6061415884a30a5625f416d865318ea19cc4bf42db8806061415883fb0b02102c13284a30a5625f40d788f50362260422c82db130d11662da897e85b7100c0c282b107f616042058265094614ac4be8999124600b46f2897e84330c0c17b897b12fa13142a84193835e000c47a896300a224c40d889811956178c5f182230ca6064c185897e832737644c38999124600b469a405b866e0aea001c1b1035e000c10c805b12da24e402884b3191a04ec2f182230996264c018807905c6116432d81e105b636f40c989bd08c211c432442db8016011c49482db1951132e0d8896d027631440f0865a80b7016c28a856712b510264b4896512ce37c44b7405b800608642548567099625bc497897108fe16ec267865318ea016c20445bb85ee102620489668997159c254805109ea2f8c32984cb127a24ec65d82f7081224d22b3c5811d09132e02884f50bc6088c09d807b0276014427a85e30446098c18582f704bd10262c0857d1bf1097e4cd8991136613042a84219836206bc48288f311e208641188909098223f432182f3120508c62c085151d0a241a10cccab17c6194c0d785810afe15f40c2855111f20f2447e82b308f6127448385150a122422001c1b1035e000c118890511e623c448684ad043213145f185510ca623e4637890284630acc2c0840b04ca) (ReplayFast.packedGroup 6 0x11cc23680bc867f11b419e82b3144e28441188473056e0cfc51483cd086e142451285230962122c15385010d2e13fc64d433f867a0ac41598ecd0052288215dc465067a0ac41598ecd144211cc15b8431075a0fd42788a23057600a41e6433d856608c417389e2863f3b7c3c983db0f190b6e2b482c6857713a43bd4265886e0e4a118c2b113c1012e15882b30ac2012c15d826505ce0bd447b823084cb012c15d82b10566158413288fb0461099602582bb05620acc2b0898b060209945be404b85620acc2b0804b00ba08c613282c683570acc1588aff161a0bac4f240bd8a121404512405d85660ac402e8a0714220b9450c405d85660ac402e82f105fa2dc202ec2b305622dfc1758b9080970acc158898b1201004e010847308ca08c40098427085213c437084e906d62c7a009c2310042113c02e81ab05b60f24025847308da0acc1588449063e14242198563002602f41aa8b3e802711cc236850905662c4c1ac8a530026140437b40bd86ae0d5452c8b2b00260ef4375404b88e611b415982b116362c2c224831f0a1210cc590856316460ef4025401385620acc18f8321004a004c04680bd0cde15a474b42db80ba11cc23686dd08520f243b9833d05b614242808b20867b0f243b9847308da0acc284850116250b6e02e83c90ee60d5c1aa8bd084630df402e802103561b7421483c90ee611cc236823104ca1424735423186fa017401081ab0dba10a41e4877308e611b4284850112b906ae0ae86dd06fa0ff202ec2b305620174118894f035508c6159895105d200f44ab41ab83560994159803d0461099615a82b7088a111c20641ab80ba0acc58c82e71661017616d82b305620cfa010c02105660ac401e805d15f62c041798afe80bb008401e805d05ce0ba4593405d80420acc01e8b0f05fe2c3201ec2b3067a00f458c8569005215bc58a8b17161a2bb4291830113c606cc56b81eb04c900f619e82e716620cf417382eb005215a42b789e5165a2cbc57884b1036606ac56d8ae3007a01741068be51a590cf615982b116122bec2b480290ade2c145838aff15d6148c25882f513c206ac570805d041a0cf4668433f95f60bb457f433d8bc218f419e42bb85760acc158833f14060bb4502433f85f20b9c50742bb86020aea19bc459148d0b4e76e8d8c857b06040c185a080430af4204835b066e0b4c1ca878d067e00843c681630566009400982b106420234361810301b62a22010c337072a0b4c3c6835b057a09f421180250036004c01083790efa0ca41c88c26872b102415e837d16360e541698163004a004c15e82b305620df4190808d02060d6c204801b067e1ae42248a79086604e40948a9c872b0b4c0b1802500260af415982b106fa0c840468103063e0d6c2048395067e1ae42278a79028a15bc57743959636111c59843918cf21a0c2d58a47072218e2169c3fb066e0b4c1ca842b00260094010801b0efa1e6c2398465194e13c42748e8a85a70cdc1ca83f505a60e4c3c9439585620adc20142d385620cdc15e827d0846009400d801300420b4c1bc877d184e1a0c2d58a4701ae0ecc29f87311ac60e6436142d3866e0e34204827d084611cc23282b308fa0b4c19484f1184e13a433c8b9517520eec31c439385660adc6e743378812108c220833707260af415886470b822f6c6b08de90132139c1bc834a866f0d6c1ca86470b822f6c6b083371bd10e56204842308810e4e204842308820d6c158864708160e543bb435b890e102416d82bd08460ac41ad83950c8e110424b435b86b60e4c20482db08fe1e321adc39308120b6c15e8423056e0d6c5f586830b5618fc52380d7184211043c6435b85622c2420482db072614c4218878d06b6108c5e486470b82291c1e382b305620adc24e814507c21e245758565079912761c9853108620af41cc86b8886310ac74b439985660ac426b809106450e4e24382bd06f20e341ad840905b6108c0b182b10862127422086470b822f6c5238beb073226444c78bfe86b71024211849d0882191432385c117b6291c5f584a107260e6431c847308da0acc1588b8d16e20d6c5c585950a11128615a82b10812108c1fa849d0882191c5ed8de909ce17046b08099069e0e5423fc47f0eed1276243840905b6125c15e447f84fa115a16dc47f05b60ac42228447129a252c5ff449784fa108c012801b002600841bc85450ef9121e204847f85622bf2204c40905790e7e2e1862f073d11f63c682d30f0111c6144829e88130d9415882b309ae0c7a1dac3b50f120f9c04686be876b0f641f0808d0d710e562e08bdb1c4e291a15ec4090ede108c1ca8769076a0af4323844106ca0b4c1b487648807100c1d644598d0e37a21dac2b115fe116432385c117b60ed46b08de908563b4a22cc4091c161dba1cac4090ede108c158839515fe31e4205c5c117b6291c1cd8bea872b10243b783710729102620484270eca0fec3b4847308ca0ac427884e916520cfc581440988e611b42048d950d161dcc28482bd0a022caa204cd951b0a1dca1fdc2b1056e10941fd8403875e14c406b8e4087f70ac415b8ef0879315f421a8bfe876b0ac415b85c117b6291c5f580d70a620ed21e3c2b115fd0e5620a82bd1db10d7604c8e4d1bd10cfe1ca83971c810b6e1588b0885a70ad415882b708560eb473983490a62)) (q (ReplayFast.packedGroup 6 0x291a245cbd517890936144826b08460932243c5c117b6291c5fe858488ff022c0ad447d8852369223dc62f0b9d11de69685230bae19ac2a64473886a143a238c5570b3111b6208843e88cb10cc679444d884e0dec22644598236047c1dd4013802638ca222c013181110f6009853681cf004c07340fb802603ea218c0131911102e009847a804f004c013433385fa0cca204c4ad00a21214017840919a2102c03c82291a36352a205c4851981102625684851901100e618800b1a51093e028824f07ad0ff621b85550b2d0f3e1c0841b1b21013e017804f00f1066e0cd83ce807f033c0a5803f0c110fee27584e910610cd619a854f1bc50f5e0288efc87931414280888a878f08b401043bb8026028c69040a58026029463643b5801e32ba1adcda9179e318a118c2310d050cf66838646807b37846e8401b84d608b414f4013807a006c0094175886a165a02ec4131899012e20a8c4c8037017400d87730872012c280859f1681017620a8c4d003610e419e817500b90d3e1b883238a02313a02ec47308ca13e42cf805c82eb0de40ba42bb84de11c20e5cae7167e072c52d42b784f239b215aca3715ae071458840bd88360e0406e8d908027004c05e42b18fb616420bac2b5056205d2159c2871cfd017602e8b3c84cb09e42e2404b88e611b4025850882eb10bc0ba404b8026006c05e40259d463882010cedb17ae374200dc01b05760994010802504e209dc39040258566115c1ad87508043008420a802500961bac1b8832285670ad415880a9085e0d3c1a484e706ca0a3a012c0210d39006e15d802500360acc012801b046a087c13281288567049c1da82b3056e10dc2aa83d6876b0dc420a84410c8a2f541da86bf1c421a9a1dacc65076a0a1c39b43b598ca38243a043ad882e09bc18b439b882a09c418b43999d5e18321cbc27108ad0c8e1f083231db50d6e14384150ef61acc1acc3e10222370a19dcc59053d0c8e2e5843c840314cc54141ab837a02e4678417581520d2205ec0bd04e21d720a0c36b067502f63ae80210de211cc23282b5056202f40ba842d03561b0c11682a30c1a2f6c61381410f0105d60f080210de211cc23284770f1a1504299832308e6119415a82b1085e050605484f3069d02f601086f1056a0ac439880bd184e1e0421780a9069e05d42738e390f1902f639883970d861d7401086f10d0a16b41ad8743017a347c3c640bd8e621a142d6875d072e1b0c1ad874303ae08d433f862f0cf22f3401086f1017a0d6411a801b043e099464740bd883609fc0a0847308ca345c10084f1017a14c454883a10b3e09943c9439780421bc413f814108e611940788d1709e638dc53f4395815205d21acce950f350c8e27880bd16710b6e0878a6e82830504047803d0edd050616d86c301ae0acc158803d0ede0c84191837906b21bc41ca878d01ba1cc40a0847308ca0ac427880bd14160e5c511439585620adc296414185b61b0c0a183590de200f43b78379056e384c3c6814108e6119415884f1017a2eec1cd8b8882830b6c361814301ae11cc232856d09e202f40a0435985b61b0c06b82b106b203641d9853f0e610e4e2178daa843f075c14b821e87230bac4f3438f9806059a1adc2711cbd0d663c680db0d850cf601086f685cb10543228bc8857700f40d583990e9906ae15d827100260ac415b82e50e62105401081ab0d9e36c419e864717b6161c27586fe85cb0e64009803d05620adc3b7802103561b746d8841505ca1da419fc64717b633da19ec2e505660ac421f844106ca0cf4190431f882a2f2215dc2bb004200f41cc86dc857709040d5802500360adc70980f105760c7c2988d6f03ae376a19ec3b50ed90aee009803d05761dba18fc1ab082a3964341863f07320b963b6843e85a30a5c70b41ab807a0acc66c81ab07321ce20d5c265007a0b940d582d085cb004c16dc03d07321dba15dc08d1da906ae01e81ab0576089c1cc8722857710541388de11d3d08c631f8bc8835710541328271002609040d58e590a6208c474f860b179a363c2a1859f0ae908c620a8271004206ac2c384e7050600f415a82b107321b743838e1509de19143b2844106ca0d1a0d5c2b319b2099401e86790d0a16b40d5823105760b461cc877285770a0c70a4231979a2f541598cd904ca1d1c6c7854307a604345e241ab9d3e0a7c144874680bb13a427587088097008436c403d809606ac179805d056200f458041ab856201741598afa80bb012c17382ff056600f4587404b809606e415881ab00ba012a0d5c2b316190176064805d16fe0ba45d3405d85de0b945c3404b83560ac4159805d0462012c239846505ea0c0415d8b5b058e00a42b48b7b16f20b4416d831f086213c405e8b7485b711cc23682b305620994746850916ed0b46291830105ea0acc15883df07ca19245a781a3168a00bc2468d2d03d6396a15dc2b105660174118856f058d08c673c82f506160c045b9405d85660ac402e833d1d9a0b6c51040bd89d21e0202ec231009611cc23282b300ba0ee405e82e707be0c7c218878109e213a450a42a79dae311a05ec2b31df2017611882b3067a2844513848b05760cfc3c4838f017a0b442c5804b0f26104434a805d06ca0ac41598ecd14420a9c0148c571452191432387590a46326c31c8bdb04e213742c340bd8f32) (ReplayFast.packedGroup 6 0x146c59d403f890606d40d781a715ee2b7c573805902c235245528a85007e1952014c575005215ea11ac2351ca90eb60468158846b09c4289421f84de182c3068bd50b822f1409c8166829b08d410f4047829a011a18ac59d08e1092618a8cee838f09cc0e34195849206521cdc2850c210d8e13d8e4886770fac22142bb850a0fc41b185f50c5a091c71142b5867610fa126ccd50c89086e20f8e430c1907f61b8839a83130dc41d641859d761642080c287097d00862e0864704010046010801109fe07f408084f904a20614080859d043506160808433030a36ec0c4844d0f060b4c38841fd802204041208021020210cc0fe821b850e06140c482ba83fb16742aa8588825b0a1c7724023837a141433d8bf6802304b421a80210b3a366c0fe8011044a3564143842304de093410d401180460064096859d086a366c09881fd08ea119c279801084373b9434f401188de004400c8023030a007c6ac844d089e040c056837d1932307c35686bb0d3e0b3c15a41fd825a167421a8101004600646cd8131048215fa0c3cbd51db504b60c38101025a089401081850313108c73b838b0a62183424b8202830f0404096822503fa13e412881870032008c0c486c50456086c3a241fd804207f414382bb88463b9438841fd804207f4096429f86f60d320fec289044a040400c802303fa04c40aa80d7148e16fc5e68e151b521c4a0fec289084609bc0c3818914ba07f412885430b1d07f60c38189030a07f2096c021025a09bc143829f0576043425f429f8202090414f42bb830a0404120826f030e39a476b8531057507f6110821d021a09440bb81fd0b9a0e3e06b8e9c853f11bc23c855d15ee2bc40808019030a0a7c3ca83bd183e2bb2096c10108de061c00c802308f20624096855d046a13e4128821b8252086a14fc28904de108c1c7412d820208fc0118019020213c4096802104de061414f873f0f2a108c141838f857635a41c7429f853e1d1429786c4853f0a24137829f0c162f346af8701032713ac0c944f1830e08d42cc8220863f08ac7174021863e13c4080869904e213ec151860b0c1a2f345ed85671d62106c3718287004212fc373810d0866151465b44f18dda105418f869909e21b2c2a7c22d1bc20a8a278c6ed082a0c7c27d82a30c1a2f6c27844fb8d32061c0c48225045613e436882511d4e0b4427d44ff847e040218fc4ff0da2153c0c28e5302021bb413882830d96089c14e86130c7e0c7a2a7c6e3083613fc36882831dca1b2227fc23b04e213fc0868e508a272f546a244ff830e062410d8221052e13ee2a185c70de513c62b38eb085b713ec2128d5c857739d414f424d9ba2182c3068bd50b8239bc632873a84030f9c23641c384f6115a080c5130202070c2128d9503a71d7c754850108ea119c38184f309d62cda0e1c6a90e3e119c008802308f2150408382010ea5040608084291b2a074c138851308ea119c27981c30d3e16cc38841c38852365413884eb167a070c59c85830ad61a1457985ad045a0e2c36241c389d6061456e827103d6079415182870c1618343008bdb038616040548a3883a7040421482711b2a165a080c51308ce004401184790202074c2a0854f049a1b2c39380db0575093612680dd01b21b8a126c01900462a0c299824d0b3a11c409382db0e75074e2128d950046144c008810104e213c427f81d30d321bcc2d9c22d180d074e06c81d289ff09c42cb44f1884a36547548a87150213fc2788a7c89ff061453984250a26061c2b785690ac629d45ef8a8309fe16640f582210e39166600c8023025113c623a84670a32145453c8a7f06f613c2100c0dd0401165e38f8bcb0e65153e289854f0d69162623a846f0a1a165a2c0c271184e2f2c3c1434d884e0d322b3c4eb0d91144e04585670486056c2c08d950e3e1d7c6c282950a261a2c3818ead0e29160600880230b0111fe121847e8b03109421481088acf159c2b6c2871885159e305860d17aa2f342b68bdb04e216046138725084e36542b3458197b609c4113838519ee16042c4859d08fa11c436845898de61e3c7078c270f0516061128e8f021a15fe04581588adb090c0c28ad515f21674138860d17b6309c2e0860b179a159c67b8bf51d2a1bcc3c18e0f0f1d159e74a87328ac310946ca424d8dc609343c7455984d60f1a2a8c2390a5b135c2bb43b7850e33dc5f9801a83a71b1414381d31b090aee0c3854f05761674296841d0c2a1c7c3998287071e3ba411284ff021a044438e83b70e5514b636586d50de6106c2998e768577153c2338479071a1504011801102020aec365853315250aee2a8871f1cde16fc2e08bd50c1a3b6c39582bb18ca1c7215dc28708e214b4399822505751546299846708f20e342a08a928a9f1a8c30a86988a8b150c2aa858d0de5144e3af847508de006400f87150a2602ec28380b914c114de12f8b0d165e0f0c54f452d830e39541db452b8d2235c2284c4371d5513fe27f8229044e1aa227fc6a304561c7a27cc011004606240c281ff03fa14fc08144dd86ee113a26dc2871c8e0aca01cc1e900720514620409181223982265c36b1ad512fe6f38176897303e477544b18836180a252ccd50b7d128e277847a8943167423e447b84e235ec15043a1874211ec704449d859e0f121c7c26f071e0aea24bc0d70b82)))) (q (q (q (ReplayFast.packedGroup 6 0x9c47148e5880e70184682809680e309b414e406f8b3a05d2034c501035500be72d818e80230044017406780221162030c0110149017e00883ba80b7004406840598022111202bc01101cd014e00880fa80a3004420540278022009a026c4270892100470780a90093360414f401f8852328200cc27f1c010046008847508de006400f850d0e2a02ec288404386e20a3a01fc59d1679004601f80110085011e1b8850501720aec760404383fa0a1c13882a10c162f54631871680231284008403f83a6392c3af82870e36318c7318bd5048e351201dc37d194100e613d8c5f09de325a01bc415087633da018ce3b054100be21e842d01f62f7a016c02f166a00b4583803105fe2cba018c02f005a00dc01c8327005a2c1c01b89ed006200bc59a8b2f007612b4253807515ce2cfc57b8405028e067459d8adf0186296c0268263007e16c201dc03b0186296a01dcb2f005e2cd40168b07006e27b4018805b1686120c023803b071a330401b89ed005e2cd40168b07009a32d45428d3b04c628ec0998147027a010c57b81f71549011e0178b35005a2c1c2418c108073011c0248b17005a2c1c01b89ed006200bc59a86570446014401c8b2280a301640168b07006e27b401886570446012458b8d3b14b60814264866915cd01260168b07006e27b4018802f1b9a2cd201cc07714b633ac01c4047805a2c1c0178b35090632542678b17005e2cd42568072807f30cc1d38c1509da37ca01bc02f166a00b4583803f165d00be02f8053005e06c456f402f83522b9c028802d160e00c4247802f008e16c42d78c1518662f8c63a8d2f1bfa31cc0c78d2d0832078c0f38049164600dc1898b171aa2324425a81bd04120e041948606806f2d0c249802d160e34bc1988be30352015c03e8b3b006e01660638a3a80af2b9c59f81cb095d01260168b071a5e0cc40d48ae700a200c419a833314762cec24880bf167e321c52d404783522b9c0168b07005e00c402c402f805a0fc4583402d805a2cd4017805e805b00b456f802f13da015c18d8b23008e2c5c1ab8a5b049e069c573402d805a01a402b82e3008e2c5c2558b2f00922a94339861f0cae16d2024c02f13da01240d08ae6809300bc4f68057005a033c0a580491686120403082e3008e177c58b40498756168a023c02f13da0c741888057166900be0178adf008e06c459a402f808e2cd45978049162e0c3c0378ae71a622a9409e802f097e1772017c02d008e2cd40248b1700de0c3c5f38b43005e01c45918067036e07ac57b4071805a011c59a8049162e01bc5738051061e2f9c5a1802f165e0c1c03c85b1186634b4029c1b715ed01260248ae7008e06a459a4049805a011c59a8b2f05ea01240388b231a660c6451d8b3b091207140294071808e2cd41ab835514b5013e246802f1baa07ac6a14047808e013c573404780ae0b8c01684ad00f605842d885af186631d40cb82bf00e20c341a18341165e2c5c51d8b3b0ce60634552804715bd01c603d802d00e22b7c0fa8c5080e32c8c0cb8071049e146c59d83450195065e0b082230cae015c171802d19c62d0c2408d4a82c3015c171816107ae2b7a0b0c1ad00f7015c1718af708122b7c0b082e308e201ea0b0c4ad00ae0b8c01682230cae33e4034c999168501666e98b2e809f016458b84ab00ae0b8c597806915ee067c56f8161154a04f43398c7f009d058610b802c80d3051c689819d15bd016602b830d164600e402b830d1646101402c405780ae0894266802d17ce15da02bcaf702c22bdc02b8af700d200b45f38b43090212b40da89ed005e01445978d4b03321954329865718662f8c11183a7031e065c03c81e503de0a2c0de813d0bed01a60da89ed06162cba01cc519167d00b601c8af702c200b459a803915ee01d4597806913da0c2c54284850346131c57341a38072069457b4075895a015e0d28ae68073015c58b802d166a2cbc03489ed06162a1403a8adf081200e45738207183101d60168b35165e01a44f68057162e0c2c542819d15ce12b41a882230cae32ec59d8df1164614642288b3e80af2a14597806913da00b459a830b059a12ac03a8af702b6015c61b85af15be2f8c63a8ddd0772097c0ce8ae719be324203ac02d166a2a14597806913da01d40b0c1ad15bd01d60a18d1280d32cbc0d78adf00d200b459a8a85034e06d45738d1d15ed01ce6118ae680d300b459a82f3060a2c5c5918dd70492058459d402d805a017e0dc89ec805b2cbc02f8a5b150a01c4026802d028606dc0d881a915ee2b7c0f4806716460c1c03a83570b622c5c619830f031e122423380ca80cf2b9c52d804d1a6628ec03985b10b5e30cc5f1818f031a114c59d81971bbe072a02fca850346019402f806900ce2a944f68b1715ce00b424b41a3965e30e458b844315be06cc4f681a315ce2a140a1802d00a237946ab82f5154a0ee403c85af17c632cc6484443888606a45734443837227b42788b17061e19dc1898b23036e2bdc221847889e30d540618b2286ab06e44f682f1017e0f5c1aa8a3b0b622cfc6198d0b031a2cea25fc1b913da00bc0328069154a2c5c24bcde5165d11e60dc89ed005e014423880790b5e31d41dc84b518722c5a238c147165d093e05780c113da0c2428c824e88cf333459d4443860e2cba1f8c301165d058628a8b3e80b3) (ReplayFast.packedGroup 6 0x1407e877f032e1d6a07ec0fd00fa00141c986ee81fb001403e875b050e01f400286ef01fa1cbc07986c10036182c5ea81a198c61c620ccceb500e1063615f83791d220d220b6c22d0545054620a812c823f090c5e140fb84ee115a03ac22700e9034607881d902da0184090807f02a501f620a82af055a18e417240639d42317a02dc05b0116054202dc11b023e0182003c06305be0f52002c00700b61d84002874b05560ab41b7807c80b7001c002874b05520abc1568d95081e109c3a7837301f5001e0cb8005000e016c2148d9503a609c40f280d1009b02ac026405b80b616740cc844e81a3079c3c2405b800a016c06881e70db5034614484230319016e37a826f0846069a003c1c500b6001c068419986f60682068c00501a2109c1bd8ca11ae61e5c0d9877081a3065c00287630f0a1b7c21a859d1ab20662003c1c5000e109c068858b03a632840e540d18b16074c0038427194203420ccc1990ee9001e0e28197000e1b7a068c0d1000a079c3b541cb800a001c37483e30db5001e15782ad084618e400385bf1cdd016e0cb86b106f6109c00286af1ae6016a0e2c005038a1abc2148d9500b70dbc02d86c6838b10a40cb8005038a36540e98ca1039638040f4826903c907a61f181e70f2d07965e5877083971d8c1f18778838b10a40cb81cb03a632840f281c50852074c22483ff000a0aac054834d1b9213cc23482d9161907960e5800503ca1d9c3c881e786de016a0f2c4290396074c6508197038a10a40e581d31942380413f80d1076e1cb20e9c19706ca0dec02d8784839710a40cb84350b3a11346ad81c581a21de202dc2ab055a016a003c271055a0abc30286830b0a0a2430185cd0c26117422a8e090036001c332853483670f8c068419786d60aa4156819681a303446298eda831b0abc156818c83330fa40cc41a1834209c40d3c287055e0ab430286130541068e6138eb30cf1067e138836b0a0a31520cbc271083e065a0cec1b7036a0c9a0ccc2a9055e107406d839f1cdd065e274833882eb075c1198da680f70afc03d85311b3a3a44273835d18cd039e1be8bee80b7016c74a407d9b0a016e280835e800b0df4002844e807704442808ca4800b00142ce819f033a00ec37a8175083e106c36f86e5057e0ddc21282a90556039c6508afb08021ba463381110ab2028c54c86cd00da016a01dc19d04e20abc1568429032e12c403e841f0346066408881a700761de20d3c0e7057e10040548c16834710a43ba837d1c02328413f87870ab21ca20ccc2870a2606620cbc2870b9a18340bb82a3027e04ec15482ab032d06760cf86d70ec20a540d1807d083e1d3c0d387571c12174c0ce41a786ee007a0d1c68b1b09067e15782ad084609f431c86030b7e182c33c85cd148e39b42c280d70a62066408881371ba21d54775875683333a3c0bb82870ec1065e57f8b0d062227920b0c4290891052e20f811989d211ea002c0050232039c21a8331055e0ab43558761052a35c434584b100fa1d54211816082330abc156837d17de1d3c3b0841f032d03ee31c86211aed0016002844f05520aac58c830d1611039e2138c24814b02340a94005850e09c405282e30872117422d859d000a0ee41f786350cd6392c3638547005a159407385cd02ee04341d640e7855e0ab45ed84b100fa309c211814a800f0a1c22e845b0d161734306858d02ee334c6e840058b3a029413882e30872001c00280e701f60fbc35e86e90f2e18d42808bf10b723014652872d044e046207dc27101f6107c20d8bcb02971b1c37a878502961e4207dc287055e0ab4301868b0b9a05dc08683c11b1e03ec36340e7850e09c415782ad0846039c31c86030b7e182c34585cd148e37440bb80d7044a04341e081551b1e1b1a073c1750f2d029605280e7036606640cf81a317e207140d38786838b10a415482af055a106c31d862f073a14cc3968ca11b2a1bf41b28daf0e69068e15782ad0dca106c2588db30d1613a474a86df0dea167426e419f8dae10a41be8ca10ead06660cf842503321ba46ca870b0f2e13ac6d78dad06ca383c0d1419f86fa067a0d9c0a501ce06cc1438423055e0ab41f985d50b9205e46b080af01320df404680ca83671d5c1be827d08460abc1568ca1084e1d3c6be8c26834f10a401d41a399461de20d0c423083e1b7a0cfcca30ead066615482ab161a2bfc1868ca2814b1aac05286c7033205d615782ad07e616b41c540a58b3a029435040e781ce0abc15582ad02ea0f1408b86a5062a1b1c0cc8196833b1a446c241998d8e0aa41558423083e106c34d86b10d6e0ddc64e82bf0a0210045b88b8b1bf60d1a0bac2af055a18c42d386030d1a103c6ca8d850d8d039e0738174832f0a540c6c6050a5505d615782ab055a18ec2d383c5021a03ee0468eb681cf0abc155840f1b2a0df4046844f08920ffc211841f083605d41e285a70d1a361407380fa82eb043408b8159047615ac3698c9f0e7905863a78c9d057e0ffc6d886d6829703cc64e83ff184103ee3c88775086a3092073c6f51c1e1e12068c2af055604441e240a5814a02e415782ab055a180c211841f089e0d941bb83610dbe16a43478da908fa1e12052c0b905560ab4314836106ca113a03ec2ad055e180a03dc42b1c822fac06b86831ada33d203cccf70d0601de31f820080eb)) (q (ReplayFast.packedGroup 6 0x4a65b58b67061227fa093c06d0251018e2ab8577064e338c09740418aaa15e2006c4f7034a06b40da800d018638dc1bf82e314ae2ccc56e89e914722b9469d84851a99003611c81b5035a06941128e3700e204cc27b857d0b1606ac2b5856500c62cec093822f033a0c9400684c10b2a143426c846309c201041dc816f15b22d545d78bb102fa12cc24281e682df0dac0a0404192b21f14095804115a22a9c16581f1074a29c2093c36f0689003627b8071026606d411c8311033a0c9416a80cb0176003400e81270a1208cc622866f02de29fa0d5c239036a38dc038813309ee0ce427e846b068608bc0d58367068b28745d7830b17510d0e11c833912b20d0c3e2812b15a50d0e0da857d0aaa10dc0ce8571064a127c26080510a8213841d1433987fa0c463e2812b15762b2c28c8ace853b21dc0de803880c720cc451886100c622620d5c85303562202044c00d1bd5020e0448083004d05060a088ce8513218471e889884af0a8c3068bdb0d2508be43e88dd033e231a114c0cf19150846115822d11210506451888104d6050208dc11b0435074614a81bd0a0e02e42d0821103a1086e0458bec842b3714036832083df08ec66541e384ae21da0e6c229115d06561708576831f0a7463d82891119050671d8dd080e30c4c03888cf050e214c71b88811dca0e6c6e3841b013236e4474407180e20504188827b108105060d18070823f0754113821480e301c405a405b9b7203cc02d40b590820ce443b407189ee38dc038859f1679026e03f802680e301c47188e37083e11ea038ce37068638dc27b85571676081c189808b00e2107c75886790d0217ac05a811f050a018c11785fd0bf630cc335809a823f08ec3f78ed510c102d611d87e91daa20ca04dc271037a36fc1b186010136063c29384530a9101c613583130116155c03880b50fde107c75886790d021894330811f09fa0b7c4448329028236d404c8db91109047e20f8bdd0a3a0d941b984cd10fa065408f40b58626022c2ab8b3b052e1414135823b016a107c5ee836506e6212c08f84d7032b07bc2a840b5850e09ac0de81e30bde197c64981cd032a147c28e80b50bce0dcc242866283c709ac2f485a103c63a4a038c287068a20a410d8070868b09ac1cc8c7a81cb039407a8026868710840c1c28708f50276420809d100906060c081830c010d066d18678815b02b4065433d8a060ac2108c2111c690ce61b58da0866b10941d8433384fa121a0b9c27f1c3203a403081728647107c19a431f97022e9c1808a1a81c31e7c3e580e10f790c4e19183130fae0c7c34285ad18c21ee2189c32306260ccc18a87c305061eb477284db0836043408b87d30a121f5219ac28509450cce191832f84e2309c34285ad0ad90c8e18987cd0f9213a427b803e80df1554037431386261f3c3ec8287083e3b943d7431386461f2418987a88647068c0e587ac834709c40d1431f9c561f3218ec4eb0fcd0c6e1438271063d0ad620a854e84eb0a441ac421f9dea09d209bc26f082e0a1c10f843f056a04dc6e143139b16317a188cd8b184d03ee07d882c843f09bc188821f1ba216fc09f848a86232f1c137821f028a37420e4cd8d013a07220cdc19b079904de09b833c831b10ac0c6421f882e087a155c3d908d902f61ee80bc800f0c44003410b84fa042a122c2850512220a0f6c36906da230202ec0d91dd1006e1b8801b048a01740f68415064507b644181ed10550176122801b10e2017443c4245808e006c155841306b6234200dc245050e0c4c20a84410c8a191c3268bd517b616b40bb810d0636383400d8e2b10ce053442f431b882a11043238bdb1c561ed2189c047048b105418988710f6211043228bd518ca218c22b80fb048a21740bb810d02990c6607d87bc86271054155c29105550c3615b88ca8607036c44b406384e2018a17fc5390a7a01420e0c32f03810ba609d8ab885cb0fd465e42df886e395a166cd31079904be09789cf13be05144f242c19c9e0f320efc52903be15da15dc3f7046635941e642af9832158c25e8c2907a50ab618582ff14090aae05c8ebe849b09345e442a987ee387a147c3711d7909b6218825a84c732c4635425f87060f340368cb6849f0d3c3f84231846233da002c0050b6d09261e883cd024230f2123c24704920ba41c84249961e0c0c4f1424795f62c0417b89e08447088c702423387ee348a111cd751c8903fe144829301fd08260908208842f232c67b889484130474013420585aa0c82083c0170016041a0fecbcb10b501de03b861281d70e1c07541f78a0a324a0f7cce3064d079e29181e683db10542208c1318bd07ae27484eb10a1002606a8026800b001400441e9800a117a0f3c00519350796146810f01b63ba20edcd4102be1a220eccbdb038e31da0e9c271050a0a6c30684eb037a071c6384199851206620e7c5050172318c5f084ca839709b45e541c5850a3172058c055016200ce2e08bdb006506ce1488371017207b20d3c4151dc9010e275827b00850336211812c8067001413e8423148e05a461380cd0066349a075c0eb184106861608dc481fb03f4028407d8a7e3a0a002c07d000903f61c481da800b001407e8423055e0ab430185cd0341065e2828291039d03f6002807d01fa1e2c3ad82ad055e106c31c86791d6213ac38740fd80fa) (ReplayFast.packedGroup 6 0xcac196825f0022014c2608ec31a2d01e600481c900f203aa021c10b008620fa085c00901d610540218275104103ae02187a88107042c1968e89057e03ac041820500a5045620b821e81c30de409440dd836600240e940d9801e0732052c0e10606028606c80dd1001026e00481a303a5006e00d8009022a026c18c87c88137006c00480a10136045400287bf04e2048a050c00900360284052412386ea071207fc0ff10f20a2c45840fb8b260922071c55504920ff2055cc23048d029620a826b062d01ce00a8072808b383c02240a186e20c4a04fc28703b9026e20a8312803704cc00d407f87ea0aea017c48d005d01ce00e8072809b0dec02640759b1633da01bc18908fe043406b8ee8804b033c09840098012026c012883b022a03ea012c1c3022a002404d809f004a00dc07188aa806f0114146889503aa09cc10b86790c0206f443840258012026c04f8115112a233401288ab00b608ec465814d02f200dc06b8bc303d90096004809b013e045401280f308fd00964668117112a0a3420a88cb042e05341c086790d0600dc3028bd506a605ea004c397004a027c0a8809b022a20c420a807f011a0024427853300ea07bc41a407f822a026c0a88831013e048c42280a5109d00961cb811504e2054404d809f1062214401280ab106a016c427400981e638140048cc505860284104400981e60e0c0b88cc502aa054c12980a100fe0022091c0f30706069c66240e38246086a052ccf707ca0a3c341404581e6381466280450142088c10480a480b708ec02d40ab867e0aaa04dc09f022a383c04d8415008620b4118883c8137027c700825504d20e4c07180ab01520a1c20a809b015e2f6204dc09b06ca317204dccd70136032a0eec295052221e20e6c0cf021106260458eb6813f062402187e3013e20820c4c189022a054420a87e1039a2f220e8cd8510350736135828718b50726021883c8383010c3f14025844e00920d3c0f3085a327c1d7853b09c9066e55f8bab077e2e5a0bcc3d9079d055e2748854829b23341ec88ca826f07e40f9411583c20152085c37918cd037e1788b9a81a32ae41e18b90816309e40e4409f882e093203ecc19033501de6d4868b0d1e1a442f885d303a101560d98004805313ac13d833c804303340584005800a217403b8005882a00841208439000a0154143807d0a7e167c70e80291dca208a03ec021000a01541438271082a037c03e811507b231a203ec415050e037c13880d1013e042c1504055809621e2002c055050e0014045823502ad001602a8287082a037c002811500fa0f64763814c822b3b94413400580aa03440ba800481bf3b944124005850e09c420a8ee508ae1be43ef8005103d01560218820800b2f2420b82870c8a191c5ea85c1178a05e45e38ecf00aa045406f8004813f027c127407d87b20aac6e1864d022e01f204fc41708221fb2049c1c100a1001604f8093000901f62d681e280f736143f84021804221740108077850e1054772881c8043074c0e6801b004204dc3f5807d07d601dc03d4137826e0a1c0d387de80fb10542d2821080ef01f44374021804204dc0f880770fd9073600d81cd072a10540f383e703ba21ca0f3c415087e191c5ed821104e231a20e6c01b072a10540f383e70399079e21f86450c8e2f545ed81e7029a04345e2821184c220820f3c43f0c9a16b477681e383c6218a010c7b110e600840f341f185661f7a0f3c7b1104221cc15b87ea83c70acc40f41dd869e221a0e9c0430f4d0736021882480f701ec1bc81cd03a61eda0e6c3e107d621ea03dc1cd0f6e01ec0e9c3df0f6507361f083eb00f621ea0d1c26f034503b61c380ed19c906b6120808b17d1068e20b8371038906762a981dc831b14fc740414f8522359a004c087029e0022006c00d10ee0a44420889909d606f40c6819384ee30320c6c5ef031904a615f812918cd02c61438c610c1618345ea8179016205da006c00d0511063e2118ee4831b02e40fb412986560d2c24c818c801b0034143826b0542182c3068bd517b633dc0948193031e08b475688851c1e1ee20c7c26b050e0a843058bd50326074c0c78dca8327318c414418f84d60a1c150860d17b633dc3058bd503a622140bb8e0f021a1ee42848559111104a613582870542183409483850fd23ab43f74129850e0a8c306860b17aa09ac15e81290326074c3f7417d89ce312a094c7e9016b05dc0bc807181660154019400d801a01c445188990346229a038c00d00e204a41168841119e21dc46c80b504e6317c0de8293068104a671b812910a6233c1388881048a063c0de81d90c1904a671b8277083e161c33c8685179a16b40c788771b52236205ac841053a233a031c16f0339003e007800b02610036038800d018a031c27b8e3700c606dc0d484d702fa155c110822f1a6227a458f82f11621018e71b84f700e2003406280c7016a05f40948063045d02d611280b482df05bc156831e82df0be4182830714110036006807109ee06dc0d484d7037238dc0d6855704420dfc1178d3102de27fc5b382f116c506b671b807102fb05f457941ab80ca30fc4a9414194f629bc09e89ce816b050414482570169069650d8e2d05e6283a0cec2fb1431003600684f71c6e01c40b78af282fb08440e68898825338dc038812902df0a2411681e31081))) (q (q (ReplayFast.packedGroup 6 0x7400b80ba8087010c193803080f3286409f89d880a7056c029819101e61284099821f108620b403a883c80a70564086815b01ae014c1bd8bef1086095c6c2827d015e1a2c21180cb0b8205aa029c159021a014c21a859d01ce3654102803107ee103c071883b107a01e441f405384fa0024029884281430b3c018403f8266028201dc32501be00c201bc247006100ce215842304fa17045ed833302d237a4203817c806300fc0d38033119200ec4628177007e00ec46281a70066232421a859d0aaa0ff4018824907ee3652018c03f034e00cc46483150062230c01b814d03ca1f1a01dc03f006623240d38315006200fc71085cd17b600ec01b814d04fa0cc414685f90a6213a408b8ee901ae188c2ea83b908460dac6bc80bd05720ecc461403b807e23040d384271b6e00ce01b814d084609f401f87491b0a2f4c280868b016e02cc65282b109d600ca01bc03f006e00ec4614037807e069c05a837b085e35cc6508037052a23141c980d70032224c20d8533074201343e3403b807e069c05a837b085e35cc6508037118a383c01d87c6816b037406c81cf0169037606e803f118200fc41c8c5f0cf22f346c2859d1191037627b8b3d09d213ac422403f830e052406e84f7022613ac01f4071850e063c038418781ba0dec2138d730293392c71e887e8163307412580b0822708e406e856d0c1a2f6c715823a80c70a1c0318e2481bb38f405a40bd9182381c4624037830e053405e80370c82227a01bc0370fa2238c2ac88c8817b00dc3e888e311c2037405e889e81bb238c01b87d1030e053447088c901ba076413f827107ba03742148031022608ac15280d7029216f43078e9e830f232401b87d111c621342758de9030e19e201bc8c9006e0cbc46f403781ba2324143804d006e0532130c4010895096e271826c829b1ff40a68e4b102105360a6825b062a00c212dc14d04b620241bd856d0c1618345ea8bdb1c42203413087f519ee328c40542618ada182c5ea8e21101a18345ed8283029a06442758ee509b631dc20d810f0a62202c25c87a084b70a0c0a5423b8fca2114138837b072600644178cf7108e03cc65187ab078e212211cc28704e20a84066870500e30a1c03841d984e20a1c11c823b05420a1c305860d17aa2f6c76d8e2b101a236c424801909d622740ec81bd10f508ee3d582b30c160c545e68d850fa108e6143818f0f560a1c0c7884903a709c414385131db500c60e988a9006221920e9c1d30ff210a411c8d95116908e61ad88648427003432081ff81d607c4066810a813b02740d941d782a206cc169816e834b09c413d816e82bb084c5244095812a099a07ec27f02ba075c684855b05be096c26184e305fe03f40ff40df834a08e406f823b1421097e276831c84af367c6c240a589ee07e45b340a1814a02843f9400189660002127c14515d904f630e844a827704f45598b610276284209ec24f155604f44fd424f827e051c4eb424d9db6204a122caad13fa04f45b2423b84720bbc5104239834a037c18282ed1425037e184830701bd08d60a881b3038a13a406d833683c703ac18d81e2834b0694716830b05ea2e4a08ac28704e20a6c3068bdb1c5638f408a4231965627ac09e8aa2845f2cac57a814713d505e61fb861a828735fc14f4141850e38fa09cc1791c7e070209ac141027204d40a18a9e8273279409c89d282a717746988017001605640a982410211089e143829101d50896280850510f105ee04f817a84470fe46764221884e3a646c34177884a10d403785551ae6097c232837d187901e61c083290c6601e2080c26f050e04040bb82250b9a0e3c0ad421f97e20064002421783f213dc1bf836f176508465d482f5143908162ce8d5883231f8c71e87de82af11846f6415589d6055a07ec19101f904a60aa810b0646054208cc1291b8e0462100c15101d612945234001841a148c23b854d000219c42f284f4800b0014189409d800a02720fcc0051c6d07ce002870c83e3001441441ed800a1ee20f3c00507d9078e002886a83bb00143fd41d5800a22e20e9c0051165073600288ae8393001447441c5800a23520e1c0051109070600287cc8367001446741a7800a231a0d1c0050fb905e600287a282e30014429416f800a21020b6c00510b1055600287e882a30014402414d800a203a094c0051029048e0028818822b0014440410b800a1fba075c00510ed037600288e481b3001446e40b5800a21f204dc9f505b2344426084bb158a2b1c28a8ac2810709bc60d8e6e80f30e041ed849c80e3182c3068bd50169018e03881768097012c006c0050019012e0238d95084a0c540254047808e03340e587f70fe2015614384eb037a065c0ec85ee808f011c143803680a7108c6c1404b88fe03640c440478fc2011c71e87f0808f09ac5e54031850e09bc018404380c605bc021831f05fa2e1a021c3091da100f620d8ee48037218c6af8878802313ac274884e801313ac274883a800b012c00481b300221eec002801b022a1fc200dc1b3002200243dd8005003621e42ac816d1116184c31f8201110e00f41b8833b10fd00f605483790105004602a8043022a00441358043045a105401e401180220702021c0430012004404d80470f39010e00480ea8023037415a801b008601e42aa843702ba15f41c18c3b079a) (ReplayFast.packedGroup 6 0x5402b850f09a213540ce84f70125005633b808b00f213dc004801e801f003c00a80ab017a288a00aca1500fe2e72007ca2d176e02cc5d040018002090c0024001801a0014045800100560df45e18159004a033c0078321007604c424a8ce3002a019405b80ac80570004002808b005600960ac807900da0092015c0050116003403c800102b2043427b8003043e03cc250802b003d000e27b80450a1e000c00f81ad009608945dc8ba3016628ba022c4f701ae00346ca8561081e007c00480d104e20a1c77381668057055400483fb0056047c0f5402b89d213ac41a40018002001200fc15f0101007600f8871003a20ea00fc4ed185e2082001c00904e23942000c08b02b2043400b8001001205541388e8f17aa182c70d40018002030c006837d09ee022c0ac812100f210cc00184291b82011407781db041201cc203807d01f206ec4cc85770796007c50a8a23015628b2001c00d09ee2564000837d002e0a640458159023a0484219802b084a06b402c8d9907060a0403e80f90376077c0018095081900ae03c815f0056020600f8a1514460204505402b82a63064170802b0375007e00f8b8901662dd200fc03101222e72000c00d09ee022c0ac810d00f210cc1dc8ca31942007c2278179081e01f401a815f01fa06c42b1856901fe2cec0008a1d175200c45c14001820203744fb89f1000228c206ec0df01ba2e22080c9ff01be2d7207fc08b0012040406840fd80f2057c02140f99862158c1e640eb93d62c4c0598b2a81a3097c0c840b581c2038a058c055001a00141bd867d000901563d787cf019a1e940d1821f0f8201543dd409d833603441e083bd156101c6038809d07820f0c533409d949a292a038ca6914d60efc527403589ae02d2017c1bd0a0616443458bdb0bd20a4c13d802903260d8c32585a10b06106c01a8525005d007600e8196808313b4058402184de2f2c3d7400d8082106c006812d00e100360b780eb001a07e4010804080e307c40b7800d033e05c2010c41b04f60272006c00d09d600840b7400d804205bc038800d01f6010420d809d81fa161a010c071001a0084275809c804307cc0108190813b01c41428041083611ea038c1ff001b00640064041801a027402081c5003203e2020c213001a1904038804102a22fdc07ec6790bda065a020c287001a1904020407183e605bc0c88271050e01c4150409d801a07e407e8641042602740b782871b8e11ea04ec27b1b8e161c34085eb1b2e04b404e40fd838607140cf81c881f709f413d819081f305b406681228143028458640f594aa294c0408a5081e30fe413040e98286018a073c2e303cd00c6180803081c70dbc01840df85fa00c206ec307006103661f18030817b0bdc01840b385ea00c2055c2f300610296177803081230bac018408185ce00c203fc30b006101be182803080c70dec11040518486024201ccee301fd002e00581a08047215c47581cb11a5005e0378017001900762f9814e802f08fc01c806f0046005c00e8287008309c4150860d17b6010200ec0fd003901063058bd50c1a09c4143807f03022fdc031401d850e346400e403980de03ac00b82910082054413f8d19036605bc0d28c5f037a19e401c818b0c01010603780230382005c0b1816f03ae13ac0c6833701b60712011cd93002f01bc2aa80d7002e010407882270046014403fce3d0215014672085310a59008e07880eb02a202e4011816e808301bc06b8051040201bc00b80510aaa00b426982e301ae14e41dc857d0b1601fc0208207052e34ac12d854b09ae15443368c490a6207ec09b8c15045239044a58947025234ba03fc06f05be0102028c06f01fa089c04080410382073408780b9029e17442f881f702dd010671e8080803b00140a581150456075200bc06f01ae10dc2aa804100fe029400e8c2305a2098c0288089002e040a040c1e303d90146113813903c6014405c80b2803b155421b80a5008201fc040807f0082155421b80a516be007416882971a560b7c26181250452320c02f82c08103155404040a581563122040c26307a501fe00c801d808201bc1bf80d70aaa0074624815f014a03f4021807f010205ca00ec06f008200141bf803106de035c21b85550156029407e80e9017a336c698801d048902f61e98e6709ee07e41088b94815732dc1c182cc814b001411a82871c7e0462028c1cd1c7e0772020c05101ea03e40208555015615a40ba82af00de10dc2aa84d501160b2405e8031086e0ee407d8d0b05520dbc05281f917622cec5aa8649143902ae2bb8be70116010a028c0310aaa01442bb81fb17ce022c05581ba80a3010421b85550ad2014405ec59b03623b5a028c04100de0dfc07a80f9086e03ec45e8d0b0592031c7274041806201bc29c84370aaa15f41fe8dbb04b2094412e80d9017a010425b805106fe138461d80dd01e2380c0458be702a60b1a06ec37f006200640d881b916be3b8461e82c681b33b2c2b940bd87fa00c403785550af215d425b8be705fe349426f8d3104662f0410b40b3816602f4527820b14c502f6106815c8167083c52f406f80de16742aa8d5b0166039c5fd823281770fa401840b786fa05e4046801f193e03bc1658214816b0df40468159178600ec1938ce3032902ce219813c80f3056c0978004803b01e40a382e8802f)) (q (ReplayFast.packedGroup 6 0x4e001800a80233bcc006400f800a0024005800f0006235a007c005001220fc0348874801700240028001001a002c007883f11a6200c15b85bf17aa004418a8c6511590046002800f00120004005883f11a6200c15b85bf179a361446b400f80020014004800b001a003c21a859d062a113414380110026052c4094013801200141438001010608ac41b88b704ca21a2008c857102e22ec473822b0081003e002800900460a1c005800104e20a8430685c11cda00f40c8400b801600342148d95001200140008133011e143c1e482311a0608ba005c00d000a00242148d950046000405d850f07922caa004c00d0016004c20784270852109422384f7001200342128429084e103c0008b1f001e03ec2c386830b560dac41d830d0ffd003e2078182801300040688009001e0042009c00d08661124064837d1b0e13dc00b80150036004a00ac0c9001a0df427b800900272ca44f4807f006202cc5998b0308062c42005c00d0866002c226800d0026113a008c0110305004e27b8001001a0df459880bb00222cf2007c0db0281002e6cc800c800f0afc0314005803a002c00384f71652001400384f7000204441dc8aa11bde3374579814514fd002e000800b001a003c1be8007000a007427b81110772004c4ed8147047e2aba009c133076a37bc00a806d024e323c06980130086345410183351a7d004e1878dc480170034007837d002a0ee400280010222002c003800d001e0df400c8012803b001c00580090037392c0aa401389ee2ae40098ac4803304cc6f7806d191e04ba00ac4d70075004e0aa85171949003e1dc80010222001c06c809b0141001e0008007000a14fc00782bf01b203b408883b90266004c6678a9e8027001c00680050a7e003c15f84270772004c14f815705b20dec0bc8e11000204cc065803b1a1a006a009c001000e0034002853f001e0afc06c80ed06f604441dc8133018a017c0098015007604ac6f7806b0362343c1534013800204cc0938a9e801f00341bd82da800f0034002801906f600041dc8007001e007401084bb0085003e003800d018a018a003c01d001a00041dc80050032001c01084bb02ae11841d4801f06f60784088813302f20a7c05380a305920b5c0138013004a08a454f802d152a003c4e9817f03ea2a5a012c12f1bde0352010c133183e2d7c0368134803f00341bd8001026613142278565025e2d7c60f401d801a001400c837b07720004099844f003a0ed46f78c6b025e03040d782030abe00b400f8a77049e2c3200fc3bd04310076006837b0002044400e803b01822a6c54e835714890076006837b0037343c29b4015801a0dec2278001017e031401d8d0f0ade027403883570275003e1dc83a9047e06ea005c00d086a167422683b9000204cc00683150256044427b800b00122a82005c00509ee003c1dc80010266003418a812b000604440058aa0801f00342148bf9018e35ca005cedb0b9a17040688e6f0021001600081110772074c005800f013e00141128ca4800b0004002805d100d003e0008133001a0c54001812b020a00fc537400b8002074c08883b9002a002c0074015801a10a427b815706f602a41c98d730a16089400a808f03720b7466e8acd156a029455e40158002032c0998225035608c2007c00d094200040e982250a1e2cda005c00d09ce0024054829e800b000400687f3105a226c13c83150006223c44b8c650c3239b2001c56100190006001800d00020014779805500160dec054834d043e055c273816108660e4c313850101c6061407084cd020e307c047803a80170034002800106f602a41a6800309ce3bcc02a821f0f7a0a5428080750cba02d43e54005801a00041bd842708920014001800b09d61ea2005c003001a10d47258054800b000c000800d000a002c3d484230f6200a477980548017000c000800d1de601540e58020800b000c3ce8191005e02c2001c00d0002000c10f800d06f6361c00282e5002a028c05381ad003a003c01d84d71d910016006837b1de6113c0d6801d002a126c02184cd09ce02fc04c842719420904002815902a6019c005868f0cc2038c290400b807205640868cbf02b6035c2df800b017203d2005c00b04e2059403d400b9d36006c0054015801a0dec0d6801d084e328400a401d801a0dec1118427018a02340438048802b0d34065808901d2135c192815719d1003e6c9823d1b120392005c8ad11ae20fc03b8874800b0c846e2832700da15bc0ac4003801a0004213837b0446000c0468ca100163ae426b803b07520142001c00d06f6113c7798d87084e3284026804b00061334738808b036e06c4112847302b2056c08680cf000a029c084856900a60b6c32c84eb003900160068ef3044a0dec1a680cb09ce02bc0bd8e870ba1000e045800d084e0dec650803b13ea0622000c001001e003410f8005046e00d410d810d1b26022c0f789f50005003e0068001062a0014000800f046e022c00680850236086c0f78079008e016c03080ef002a2aa4162802713ea094c1288255006e06a410e8d0f0186025c2b180f0801f08dc00a800e803b2ee45b68b4d145e2e8c0278bbe802b00d4006400f811608dc03c81ef04360054007815f13ea00da007c21b021a022c11b807903de03dc4fa8037195a00740074015811608dc03c81ef010a) (q (ReplayFast.packedGroup 3 0xc00080050012001c0078271050e0a843068bdb0c162f345ea8011001a002c715801306f600cc0e84013819a0932008c00b0006001400480070322003c72e885a800f003c004800504e2001c143814b10a200440fe4007801e002c3208271001200140008007045a000c5e588a4800f002c320800f00120014151860d17b6001c71588a1002206644524007801a005400580a9053e001c009815700120b646168005079203ac0da8af4802b003c151860d050e182c0058271071a001427b84eb15e62cf459485650ade15ac0c0802d16662ce429181c7037e0054254848103d218dc073401580de01fc58f80c913d1) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18151 : (runProg 6 (evenMask 217) (s18151,get4 s18151 0) p18151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h88 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s18151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5141 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1356,(R Z6838 u64 64),Z1356,Z1356⟩,(R u109 Z2319 109),Z3589⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R Z5554 u87 87),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R Z7198 u16 16) u80 80),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,(R u49 Z2524 49),Z3877⟩,⟨⟨Z506,(R Z6002 u108 108),Z506,Z506⟩,⟨Z1833,(R (R Z7447 u16 16) u80 80),Z1833,Z1833⟩,(R u56 (R u39 Z2795 39) 56),(R Z4322 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6512,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z2084 45),Z7742,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3151 93) 109),Z4604⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5420 u86 86) u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1410,(R Z6863 u108 108),Z1410,Z1410⟩,(R u45 Z2338 45),Z3671⟩,⟨⟨(R u72 Z275 72),Z5619,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7302 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2557 113),(R Z4067 u87 87)⟩,⟨⟨Z547,Z6184,Z547,Z547⟩,⟨(R Z1866 u108 108),(R (R Z7464 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z4428 u96 96)⟩,⟨⟨(R u84 Z1018 84),Z6588,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2159,Z7782,Z2159,Z2159⟩,Z3317,Z4911⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5459 u86 86) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u124 Z1455 124),(R (R Z7021 u64 64) u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3741⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5708 u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1751,(R Z7376 u64 64),Z1751,Z1751⟩,(R u113 Z2613 113),Z4103⟩,⟨⟨Z579,Z6288,Z579,Z579⟩,⟨Z1962,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1962,Z1962⟩,(R Z2997 u126 126),Z4492⟩,⟨⟨(R u93 Z1088 93),Z6676,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2199,Z3452,Z4990⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5516 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1493 93),Z7124,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2506 113),Z3829⟩,⟨⟨Z478,Z5773,Z478,Z478⟩,⟨(R Z1817 u103 103),(R (R Z7413 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2719 113),Z4156⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6400 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z7698 u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z3080 124),(R Z4551 u96 96)⟩,⟨⟨Z1307,(R (R Z6783 u16 16) u80 80),Z1307,Z1307⟩,Z2249,Z3503,(R Z5089 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5148,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1365,Z6842,Z1365,Z1365⟩,(R u109 Z2323 109),Z3613⟩,⟨⟨(R u72 Z180 72),(R Z5572 u87 87),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1557 29),(R Z7265 u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2529 49),Z3881⟩,⟨⟨Z510,Z6016,Z510,Z510⟩,⟨Z1837,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R (R Z2834 u103 103) u120 120),(R Z4336 u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6528,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z2121 109),(R Z7749 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u62 (R Z3183 u61 61) 62),Z4652⟩⟩,⟨⟨⟨Z35,(R (R Z5426 u86 86) u87 87),Z35,Z35⟩,⟨Z1416,(R Z6867 u108 108),Z1416,Z1416⟩,(R u109 Z2359 109),Z3682⟩,⟨⟨(R u72 Z288 72),(R Z5653 u96 96),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7323,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2577 49),(R Z4078 u96 96)⟩,⟨⟨(R Z560 u79 79),Z6212,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2928 113),Z4443⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6612,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2180,(R Z7798 u108 108),Z2180,Z2180⟩,Z3335,(R (R Z4955 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5467 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1473 29),Z7057,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2483 u80 80) u108 108),Z3762⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5716 u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1762,(R (R Z7382 u64 64) u108 108),Z1762,Z1762⟩,(R u113 Z2617 113),(R Z4130 u86 86)⟩,⟨⟨(R Z588 u16 16),(R (R Z6300 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1972,(R Z7538 u64 64),Z1972,Z1972⟩,(R Z3021 u60 60),(R Z4513 u96 96)⟩,⟨⟨(R Z1119 u24 24),(R Z6700 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2232,Z3458,(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5526 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1500,Z7143,Z1500,Z1500⟩,(R u113 Z2511 113),Z3847⟩,⟨⟨Z491,Z5797,Z491,Z491⟩,⟨Z1821,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u62 (R u56 Z2748 56) 62),Z4167⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z6420,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u39 Z2032 39),(R Z7713 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3089 124),Z4564⟩,⟨⟨Z1321,(R (R Z6788 u16 16) u80 80),Z1321,Z1321⟩,Z2257,Z3528,(R Z5097 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5156,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1374,(R Z6849 u108 108),Z1374,Z1374⟩,(R u45 Z2330 45),Z3617⟩,⟨⟨(R u84 Z187 84),Z5593,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z7286 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2549 113),Z3885⟩,⟨⟨(R u15 Z519 15),(R Z6028 u64 64),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1848,(R (R Z7456 u16 16) u80 80),Z1848,Z1848⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),(R Z4366 u86 86)⟩,⟨⟨(R u84 Z924 84),(R Z6544 u108 108),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2145,(R Z7769 u108 108),Z2145,Z2145⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),Z4671⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5434 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6875,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R Z2381 u126 126),Z3718⟩,⟨⟨(R u15 Z314 15),(R Z5662 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7362,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2589 49),Z4087⟩,⟨⟨(R Z564 u79 79),Z6252,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1924,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z1924,Z1924⟩,Z2946,Z4452⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z6636 u108 108),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z2185 u108 108),Z7809,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3352,(R (R Z4968 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5475 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1484 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2487 u80 80) u108 108),Z3773⟩,⟨⟨(R u65 Z441 65),(R Z5724 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u39 Z1771 39),Z7389,(R u39 Z1771 39),(R u39 Z1771 39)⟩,(R u124 (R u84 Z2663 84) 124),Z4142⟩,⟨⟨(R Z612 u80 80),(R (R Z6316 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1976,(R Z7596 u64 64),Z1976,Z1976⟩,(R u124 Z3028 124),(R Z4520 u96 96)⟩,⟨⟨Z1174,(R Z6763 u64 64),Z1174,Z1174⟩,(R Z2238 u108 108),Z3464,Z5020⟩⟩,⟨⟨⟨Z141,(R (R Z5533 u87 87) u96 96),Z141,Z141⟩,⟨(R u62 (R u29 Z1504 29) 62),Z7183,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2515 113),Z3857⟩,⟨⟨Z497,Z5968,Z497,Z497⟩,⟨Z1825,(R (R (R Z7437 u16 16) u80 80) u108 108),Z1825,Z1825⟩,(R (R Z2781 u120 120) u126 126),Z4172⟩,⟨⟨(R Z720 u80 80),Z6436,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z7734 u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 (R Z3099 u108 108) 124),Z4587⟩,⟨⟨Z1327,Z6801,Z1327,Z1327⟩,(R u45 Z2299 45),Z3540,(R Z5114 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5173,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1406,(R Z6856 u108 108),Z1406,Z1406⟩,(R u45 Z2334 45),Z3633⟩,⟨⟨Z247,(R Z5603 u96 96),Z247,Z247⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z7297 u16 16) u80 80),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u113 Z2553 113),Z4050⟩,⟨⟨Z536,(R Z6098 u64 64),Z536,Z536⟩,⟨Z1856,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1856,Z1856⟩,(R u56 Z2846 56),(R Z4403 u87 87)⟩,⟨⟨(R Z960 u20 20),(R Z6574 u108 108),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2152,(R Z7775 u64 64),Z2152,Z2152⟩,Z3260,Z4692⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5454 u86 86) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,Z2435,Z3733⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z5675,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1712,(R Z7370 u108 108),Z1712,Z1712⟩,(R u113 Z2603 113),Z4096⟩,⟨⟨Z569,Z6272,Z569,Z569⟩,⟨Z1945,(R (R Z7480 u16 16) u80 80),Z1945,Z1945⟩,(R u124 Z2976 124),Z4476⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z6652 u64 64) u108 108),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z2189,(R Z7823 u108 108),Z2189,Z2189⟩,Z3422,(R Z4974 u87 87)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5489 u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1489 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2496 49),Z3800⟩,⟨⟨Z471,(R Z5746 u96 96),Z471,Z471⟩,⟨(R Z1812 u103 103),(R (R Z7403 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2681,(R Z4148 u96 96)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6330 u16 16) u80 80),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u39 Z1987 39),(R (R Z7617 u64 64) u108 108),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3035 124),(R Z4532 u96 96)⟩,⟨⟨(R u93 Z1286 93),Z6771,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2243,Z3489,Z5028⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5541 u87 87) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z7194 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2519 113),Z3873⟩,⟨⟨Z501,Z5992,Z501,Z501⟩,⟨Z1829,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1829,Z1829⟩,(R (R Z2785 u86 86) u126 126),(R (R Z4313 u86 86) u87 87)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z6448 u64 64),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u72 Z2069 72),Z7738,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 (R Z3103 u108 108) 124),Z4599⟩,⟨⟨Z1352,(R Z6817 u64 64),Z1352,Z1352⟩,(R u109 Z2315 109),Z3575,Z5128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5142 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1357,Z6839,Z1357,Z1357⟩,(R u109 Z2320 109),Z3591⟩,⟨⟨(R u72 Z174 72),(R Z5558 u87 87),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1554 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2525 49),Z3878⟩,⟨⟨Z507,(R Z6004 u108 108),Z507,Z507⟩,⟨Z1834,(R (R Z7448 u16 16) u80 80),Z1834,Z1834⟩,(R u56 Z2796 56),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z2110 109),Z7743,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4618⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5421 u86 86) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1411,(R Z6864 u108 108),Z1411,Z1411⟩,(R u62 (R u45 Z2339 45) 62),Z3672⟩,⟨⟨(R u72 Z277 72),Z5620,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7303 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2558 113),Z4070⟩,⟨⟨Z548,Z6192,Z548,Z548⟩,⟨(R Z1868 u108 108),(R (R Z7466 u16 16) u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u49 Z2895 49),Z4432⟩,⟨⟨(R u84 Z1019 84),Z6592,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2170,Z7787,Z2170,Z2170⟩,Z3328,Z4916⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5463 u86 86) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z7035 u64 64),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3756⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5710 u96 96),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1753,(R Z7377 u108 108),Z1753,Z1753⟩,(R u113 Z2614 113),Z4104⟩,⟨⟨Z580,(R Z6290 u64 64),Z580,Z580⟩,⟨Z1963,(R (R Z7486 u16 16) u80 80),Z1963,Z1963⟩,Z2999,Z4496⟩,⟨⟨Z1101,Z6680,Z1101,Z1101⟩,Z2209,Z3454,Z4993⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5521 u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1495 93),Z7126,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2507 113),Z3830⟩,⟨⟨Z486,Z5778,Z486,Z486⟩,⟨Z1818,(R (R (R Z7416 u16 16) u80 80) u108 108),Z1818,Z1818⟩,(R u113 Z2720 113),Z4162⟩,⟨⟨Z671,Z6408,Z671,Z671⟩,⟨(R (R u39 Z2001 39) u47 47),Z7700,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z3083 124),Z4555⟩,⟨⟨Z1309,(R (R Z6784 u16 16) u80 80),Z1309,Z1309⟩,Z2251,Z3505,(R (R Z5091 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5150,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1368,Z6843,Z1368,Z1368⟩,(R u109 Z2325 109),Z3614⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R Z5576 u87 87),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u29 Z1564 29),(R Z7271 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2530 49),Z3882⟩,⟨⟨Z511,Z6020,Z511,Z511⟩,⟨Z1838,(R (R Z7453 u16 16) u80 80),Z1838,Z1838⟩,(R (R Z2835 u87 87) u120 120),(R Z4347 u86 86)⟩,⟨⟨Z883,Z6534,Z883,Z883⟩,⟨(R u109 Z2122 109),(R Z7750 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3211,Z4655⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5430 u86 86) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1419,(R (R Z6868 u64 64) u108 108),Z1419,Z1419⟩,(R u109 Z2360 109),Z3684⟩,⟨⟨Z291,(R Z5654 u96 96),Z291,Z291⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7344,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2578 49),(R Z4079 u96 96)⟩,⟨⟨(R Z561 u79 79),Z6220,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u109 Z1905 109),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2933 113),Z4446⟩,⟨⟨(R u84 Z1025 84),(R Z6626 u64 64),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2182,(R Z7801 u108 108),Z2182,Z2182⟩,Z3337,(R Z4956 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5468 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1474 29),Z7059,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2484 u80 80) u108 108),Z3763⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5718 u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1763,Z7383,Z1763,Z1763⟩,Z2626,Z4138⟩,⟨⟨Z593,(R (R Z6310 u16 16) u80 80),Z593,Z593⟩,⟨Z1973,(R (R Z7551 u64 64) u108 108),Z1973,Z1973⟩,(R Z3022 u60 60),(R Z4515 u96 96)⟩,⟨⟨Z1167,(R Z6706 u64 64),Z1167,Z1167⟩,Z2235,Z3460,(R Z5005 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5527 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1501 29),(R Z7156 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2512 113),Z3850⟩,⟨⟨Z492,Z5842,Z492,Z492⟩,⟨Z1822,(R (R Z7434 u16 16) u80 80),Z1822,Z1822⟩,(R u62 (R u56 Z2749 56) 62),Z4168⟩,⟨⟨(R Z696 u13 13),(R Z6424 u108 108),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z7718,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u124 Z3091 124),Z4567⟩,⟨⟨Z1322,(R (R Z6789 u16 16) u80 80),Z1322,Z1322⟩,Z2260,Z3531,(R (R Z5104 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5159,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1380,Z6850,Z1380,Z1380⟩,(R u45 Z2331 45),Z3618⟩,⟨⟨(R u1 Z195 1),(R Z5598 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1568 29),(R Z7291 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2550 113),Z3886⟩,⟨⟨Z522,Z6036,Z522,Z522⟩,⟨Z1850,(R (R Z7457 u16 16) u80 80),Z1850,Z1850⟩,(R (R Z2839 u87 87) u103 103),(R Z4374 u87 87)⟩,⟨⟨(R Z934 u86 86),Z6548,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z2146,Z7770,Z2146,Z2146⟩,Z3242,Z4676⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5438 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1442,(R Z6882 u64 64),Z1442,Z1442⟩,(R u109 Z2409 109),Z3719⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z5667,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7363 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2590 49),Z4088⟩,⟨⟨Z565,Z6256,Z565,Z565⟩,⟨Z1936,(R (R Z7474 u16 16) u80 80),Z1936,Z1936⟩,(R u62 Z2965 62),Z4466⟩,⟨⟨(R u84 Z1031 84),(R Z6640 u108 108),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z2186 u108 108),(R Z7811 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357,(R Z4969 u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5476 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1485 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2490 49),Z3793⟩,⟨⟨(R u65 Z447 65),(R Z5732 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1789,(R Z7391 u64 64),Z1789,Z1789⟩,(R u124 Z2668 124),Z4143⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u39 Z1981 39),(R Z7604 u64 64),(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u124 Z3029 124),(R Z4526 u96 96)⟩,⟨⟨Z1254,(R (R Z6764 u16 16) u80 80),Z1254,Z1254⟩,(R Z2239 u108 108),Z3465,Z5022⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5535 u87 87) u96 96),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1505 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2516 113),Z3861⟩,⟨⟨Z498,Z5980,Z498,Z498⟩,⟨Z1826,(R (R Z7439 u16 16) u80 80),Z1826,Z1826⟩,(R (R (R Z2782 u86 86) u120 120) u126 126),Z4186⟩,⟨⟨(R Z721 u80 80),Z6440,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u56 Z2042 56),Z7735,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3100 124),Z4588⟩,⟨⟨Z1343,(R Z6805 u64 64),Z1343,Z1343⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3542,(R Z5116 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5182,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1407,Z6857,Z1407,Z1407⟩,(R u62 (R u45 Z2335 45) 62),Z3641⟩,⟨⟨Z266,(R Z5607 u96 96),Z266,Z266⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7298 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2554 113),Z4051⟩,⟨⟨Z541,(R Z6100 u64 64),Z541,Z541⟩,⟨Z1857,(R (R (R Z7461 u16 16) u80 80) u108 108),Z1857,Z1857⟩,(R u56 Z2852 56),(R Z4418 u87 87)⟩,⟨⟨(R Z988 u87 87),(R Z6576 u108 108),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2156,(R Z7776 u108 108),Z2156,Z2156⟩,Z3263,Z4708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5455 u86 86) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u124 Z1449 124),(R (R Z6944 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z5687,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨Z1735,Z7372,Z1735,Z1735⟩,(R u113 Z2604 113),Z4098⟩,⟨⟨Z573,Z6276,Z573,Z573⟩,⟨Z1948,(R (R Z7481 u16 16) u80 80),Z1948,Z1948⟩,(R u124 Z2986 124),Z4486⟩,⟨⟨(R u84 Z1039 84),Z6660,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2191,(R Z7824 u108 108),Z2191,Z2191⟩,Z3427,(R Z4978 u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5498 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1490 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2497 49),Z3823⟩,⟨⟨Z472,Z5755,Z472,Z472⟩,⟨(R Z1813 u103 103),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u49 Z2682 49),Z4151⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z6332 u16 16) u80 80),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u39 Z1989 39),Z7688,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3044,(R Z4535 u96 96)⟩,⟨⟨(R u93 Z1287 93),Z6774,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2244,Z3493,Z5042⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z5545 u87 87),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2521 113),Z3874⟩,⟨⟨Z503,Z5994,Z503,Z503⟩,⟨Z1830,(R (R Z7444 u16 16) u80 80),Z1830,Z1830⟩,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z6496,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u72 Z2071 72),Z7739,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u124 (R Z3104 u108 108) 124),Z4600⟩,⟨⟨Z1353,Z6830,Z1353,Z1353⟩,(R u109 Z2316 109),Z3581,Z5133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5143 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1359,Z6840,Z1359,Z1359⟩,(R u109 Z2321 109),Z3594⟩,⟨⟨(R u84 Z175 84),(R Z5567 u87 87),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u29 Z1555 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2526 49),Z3879⟩,⟨⟨Z508,Z6008,Z508,Z508⟩,⟨Z1835,(R (R Z7450 u16 16) u80 80),Z1835,Z1835⟩,(R u56 (R u39 Z2797 39) 56),(R Z4329 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6520,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2115 109),(R Z7747 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4619⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5424 u86 86) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1413,(R Z6865 u108 108),Z1413,Z1413⟩,(R u109 Z2356 109),Z3675⟩,⟨⟨(R u72 Z284 72),Z5642,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7305 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2575,Z4075⟩,⟨⟨Z554,Z6204,Z554,Z554⟩,⟨(R Z1869 u108 108),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u49 Z2902 49),Z4434⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6596,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z2171,(R Z7795 u64 64),Z2171,Z2171⟩,Z3331,Z4920⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5464 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1468 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2469,Z3758⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5711 u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1760,(R Z7378 u108 108),Z1760,Z1760⟩,(R u113 Z2615 113),Z4118⟩,⟨⟨Z581,(R Z6292 u64 64),Z581,Z581⟩,⟨Z1969,Z7522,Z1969,Z1969⟩,Z3018,Z4510⟩,⟨⟨Z1114,(R Z6688 u64 64),Z1114,Z1114⟩,(R Z2211 u47 47),Z3455,Z4997⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5522 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1498 93),(R Z7136 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2509 113),Z3842⟩,⟨⟨Z488,Z5782,Z488,Z488⟩,⟨Z1819,(R (R Z7418 u16 16) u80 80),Z1819,Z1819⟩,Z2731,Z4163⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6412,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z2030,(R Z7705 u108 108),Z2030,Z2030⟩,(R u124 Z3085 124),Z4556⟩,⟨⟨Z1316,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1316,Z1316⟩,Z2253,Z3506,(R Z5092 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5151,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1369,(R Z6847 u64 64),Z1369,Z1369⟩,(R u109 Z2328 109),Z3615⟩,⟨⟨(R u72 Z185 72),(R Z5580 u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z7273 u108 108),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u49 Z2531 49),Z3883⟩,⟨⟨Z512,Z6024,Z512,Z512⟩,⟨Z1845,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1845,Z1845⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z4349 u86 86)⟩,⟨⟨(R Z906 u20 20),Z6536,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2136,(R (R Z7753 u64 64) u108 108),Z2136,Z2136⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),Z4656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5432 u86 86) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1425,Z6869,Z1425,Z1425⟩,(R u109 Z2362 109),Z3688⟩,⟨⟨(R Z298 u86 86),(R Z5657 u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7345,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2579 49),Z4082⟩,⟨⟨Z562,Z6228,Z562,Z562⟩,⟨(R u109 Z1906 109),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2934 113),Z4447⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z6628 u64 64),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z2183 u108 108),(R (R Z7802 u64 64) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3339,(R Z4957 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5472 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1477 29),(R Z7061 u108 108),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2485 u80 80),Z3764⟩,⟨⟨(R u1 Z408 1),(R Z5719 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1765,Z7384,Z1765,Z1765⟩,Z2628,Z4139⟩,⟨⟨Z594,(R (R Z6312 u16 16) u80 80),Z594,Z594⟩,⟨Z1974,Z7557,Z1974,Z1974⟩,(R Z3023 u60 60),(R Z4516 u96 96)⟩,⟨⟨(R Z1170 u24 24),(R Z6708 u64 64),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z2236 u108 108),Z3462,(R Z5007 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5531 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1502 29),(R (R Z7157 u64 64) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2513 113),Z3852⟩,⟨⟨Z495,Z5960,Z495,Z495⟩,⟨Z1823,(R (R Z7435 u16 16) u80 80),Z1823,Z1823⟩,(R u56 Z2750 56),Z4170⟩,⟨⟨(R Z718 u80 80),Z6428,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u39 Z2035 39),Z7723,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3093 124),Z4568⟩,⟨⟨Z1323,(R (R Z6791 u16 16) u80 80),Z1323,Z1323⟩,(R Z2263 u60 60),Z3536,(R Z5108 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5160,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1383,Z6851,Z1383,Z1383⟩,(R u62 (R u45 Z2332 45) 62),Z3619⟩,⟨⟨(R u65 Z239 65),(R Z5599 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z7294 u16 16) u80 80),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2551 113),Z3950⟩,⟨⟨(R u15 Z524 15),Z6084,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1851,(R (R Z7458 u16 16) u80 80),Z1851,Z1851⟩,(R u56 Z2841 56),(R (R Z4378 u87 87) u96 96)⟩,⟨⟨Z936,Z6552,Z936,Z936⟩,⟨Z2150,Z7771,Z2150,Z2150⟩,Z3245,Z4690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5445 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u124 Z1443 124),(R Z6931 u64 64),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2411 109),Z3725⟩,⟨⟨(R u15 Z317 15),Z5671,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7366,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2591 49),Z4094⟩,⟨⟨Z567,Z6260,Z567,Z567⟩,⟨Z1937,(R (R Z7477 u16 16) u80 80),Z1937,Z1937⟩,(R Z2970 u60 60),Z4467⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z6648 u108 108),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z2187,(R Z7816 u64 64),Z2187,Z2187⟩,Z3359,(R Z4970 u87 87)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5480 u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1486 93),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2493 49),Z3794⟩,⟨⟨Z455,(R Z5733 u96 96),Z455,Z455⟩,⟨Z1800,(R (R Z7400 u16 16) u80 80),Z1800,Z1800⟩,(R u124 (R u84 Z2669 84) 124),(R Z4146 u96 96)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u39 Z1983 39),Z7607,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3031 124),(R Z4527 u96 96)⟩,⟨⟨(R u29 Z1255 29),Z6766,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2240 u108 108),Z3467,Z5023⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5536 u87 87) u96 96),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1506 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2517 113),Z3866⟩,⟨⟨Z499,Z5988,Z499,Z499⟩,⟨Z1827,(R (R Z7440 u16 16) u80 80),Z1827,Z1827⟩,(R (R Z2783 u86 86) u120 120),Z4187⟩,⟨⟨Z722,Z6444,Z722,Z722⟩,⟨(R u56 Z2044 56),Z7736,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 (R Z3101 u108 108) 124),Z4595⟩,⟨⟨Z1347,Z6809,Z1347,Z1347⟩,(R u109 Z2313 109),Z3543,Z5117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5418 u86 86) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1408,Z6858,Z1408,Z1408⟩,(R u45 Z2336 45),Z3642⟩,⟨⟨Z267,Z5611,Z267,Z267⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7299 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2555 113),Z4052⟩,⟨⟨Z542,(R Z6144 u108 108),Z542,Z542⟩,⟨Z1860,(R (R Z7462 u16 16) u80 80),Z1860,Z1860⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4422⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6580,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2157,(R Z7777 u108 108),Z2157,Z2157⟩,(R u124 Z3296 124),(R Z4907 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5457 u86 86) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1453 84),(R Z6958 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R (R Z2457 u16 16) u47 47),Z3737⟩,⟨⟨(R u72 Z380 72),Z5693,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1736,Z7373,Z1736,Z1736⟩,(R u113 Z2605 113),Z4099⟩,⟨⟨Z574,Z6280,Z574,Z574⟩,⟨Z1951,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1951,Z1951⟩,(R u124 Z2987 124),Z4487⟩,⟨⟨(R u29 Z1044 29),Z6664,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2197,(R (R Z7831 u64 64) u108 108),Z2197,Z2197⟩,Z3434,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5510 u87 87) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1491 93),Z7096,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2502 49),Z3826⟩,⟨⟨Z475,Z5756,Z475,Z475⟩,⟨(R Z1814 u103 103),(R (R Z7406 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u49 Z2687 49),Z4152⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u39 Z1996 39),Z7692,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3051,(R Z4536 u96 96)⟩,⟨⟨(R u93 Z1293 93),(R Z6778 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2246,Z3496,Z5050⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z5546 u87 87),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7196 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,Z2522,Z3875⟩,⟨⟨Z504,Z5996,Z504,Z504⟩,⟨Z1831,(R (R Z7445 u16 16) u80 80),Z1831,Z1831⟩,Z2787,(R Z4319 u86 86)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6500,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u72 Z2074 72),(R Z7740 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u109 (R u93 Z3147 93) 109),Z4602⟩,⟨⟨Z1354,Z6831,Z1354,Z1354⟩,(R u109 Z2317 109),Z3582,(R Z5138 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5147 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1360,(R Z6841 u108 108),Z1360,Z1360⟩,(R u109 Z2322 109),Z3595⟩,⟨⟨(R u72 Z178 72),(R Z5571 u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u49 Z2528 49),Z3880⟩,⟨⟨Z509,Z6012,Z509,Z509⟩,⟨Z1836,(R (R Z7451 u16 16) u80 80),Z1836,Z1836⟩,(R u39 Z2807 39),(R Z4332 u86 86)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6524,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2116 109),(R Z7748 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5425 u86 86) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1414,(R Z6866 u108 108),Z1414,Z1414⟩,(R u109 Z2357 109),Z3677⟩,⟨⟨(R u72 Z286 72),Z5646,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1659,Z7315,Z1659,Z1659⟩,(R u49 Z2576 49),Z4076⟩,⟨⟨(R Z559 u79 79),(R Z6208 u108 108),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1870 u108 108),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u49 Z2908 49),Z4442⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z6600 u64 64),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z2179,(R Z7797 u108 108),Z2179,Z2179⟩,Z3333,(R (R Z4952 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5466 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1470 29),Z7055,(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2475,Z3759⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5712 u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1761,(R Z7379 u108 108),Z1761,Z1761⟩,(R u113 Z2616 113),Z4119⟩,⟨⟨Z585,(R (R Z6294 u16 16) u80 80),Z585,Z585⟩,⟨Z1971,(R Z7530 u64 64),Z1971,Z1971⟩,(R Z3020 u60 60),Z4512⟩,⟨⟨(R Z1117 u24 24),Z6696,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z2212 u47 47),Z3456,(R Z5002 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5523 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1499 93),(R Z7138 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2510 113),Z3843⟩,⟨⟨Z489,Z5796,Z489,Z489⟩,⟨Z1820,(R (R Z7421 u16 16) u80 80),Z1820,Z1820⟩,Z2734,Z4166⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z6416,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u39 Z2031 39),Z7707,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 Z3087 124),Z4563⟩,⟨⟨Z1318,(R (R Z6787 u16 16) u80 80),Z1318,Z1318⟩,Z2255,Z3527,(R Z5093 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5152,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,Z6848,Z1370,Z1370⟩,Z2329,Z3616⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R Z5587 u96 96),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u29 Z1566 29),(R (R Z7277 u64 64) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2532 49),Z3884⟩,⟨⟨(R u15 Z518 15),(R Z6026 u64 64),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1847,(R (R Z7455 u16 16) u80 80),Z1847,Z1847⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),(R Z4351 u86 86)⟩,⟨⟨(R Z907 u20 20),(R Z6542 u108 108),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2144,(R Z7767 u64 64),Z2144,Z2144⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),Z4670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5433 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6874,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2364 109),Z3710⟩,⟨⟨Z300,(R Z5658 u96 96),Z300,Z300⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7348,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2588 49),Z4083⟩,⟨⟨(R Z563 u79 79),Z6244,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u109 Z1917 109),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2942,Z4451⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z6632 u108 108),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R Z2184 u108 108),Z7803,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3351,(R Z4965 u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5474 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7066,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R (R Z2486 u80 80) u108 108),Z3767⟩,⟨⟨(R u65 Z434 65),(R Z5720 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u39 Z1770 39),Z7388,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2652 u20 20) u60 60),Z4140⟩,⟨⟨Z605,(R (R Z6314 u16 16) u80 80),Z605,Z605⟩,⟨Z1975,Z7588,Z1975,Z1975⟩,(R Z3024 u60 60),(R Z4519 u96 96)⟩,⟨⟨(R Z1172 u24 24),(R (R Z6749 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2237 u108 108),Z3463,(R Z5011 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5532 u87 87) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1503 29),(R (R Z7173 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2514 113),Z3855⟩,⟨⟨Z496,Z5964,Z496,Z496⟩,⟨Z1824,(R (R Z7436 u16 16) u80 80),Z1824,Z1824⟩,(R u62 Z2754 62),Z4171⟩,⟨⟨(R Z719 u80 80),Z6432,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7733,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3096 124),Z4572⟩,⟨⟨Z1325,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1325,Z1325⟩,(R Z2267 u60 60),Z3538,(R Z5110 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5172,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1394,(R Z6855 u64 64),Z1394,Z1394⟩,(R u45 Z2333 45),Z3620⟩,⟨⟨Z244,(R Z5601 u96 96),Z244,Z244⟩,⟨(R u93 Z1592 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2552 113),Z3970⟩,⟨⟨(R u15 Z531 15),Z6092,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1854,(R (R Z7459 u16 16) u80 80),Z1854,Z1854⟩,(R u56 Z2843 56),(R Z4402 u87 87)⟩,⟨⟨(R Z959 u20 20),Z6564,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2151,Z7774,Z2151,Z2151⟩,Z3258,Z4691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5448 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1447 84),(R (R Z6937 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2420 109),Z3730⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z5674,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7369 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2602 113),Z4095⟩,⟨⟨Z568,(R Z6268 u108 108),Z568,Z568⟩,⟨Z1943,(R (R Z7479 u16 16) u80 80),Z1943,Z1943⟩,(R u124 Z2975 124),(R Z4472 u96 96)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z6650 u64 64) u108 108),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z2188 u108 108),(R Z7818 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372,(R Z4973 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5488 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1488 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2494 49),Z3799⟩,⟨⟨Z459,(R Z5742 u96 96),Z459,Z459⟩,⟨Z1801,(R (R Z7402 u16 16) u80 80),Z1801,Z1801⟩,(R u124 (R u84 Z2674 84) 124),(R Z4147 u96 96)⟩,⟨⟨(R Z615 u108 108),(R (R Z6328 u16 16) u80 80),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u39 Z1984 39),(R Z7611 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3032 124),(R Z4531 u96 96)⟩,⟨⟨(R u93 Z1281 93),Z6770,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2241,Z3488,Z5024⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5537 u87 87) u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7193 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2518 113),Z3868⟩,⟨⟨Z500,Z5990,Z500,Z500⟩,⟨Z1828,(R (R Z7442 u16 16) u80 80),Z1828,Z1828⟩,(R (R (R Z2784 u86 86) u120 120) u126 126),Z4188⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z6446 u64 64),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z2067,Z7737,Z2067,Z2067⟩,(R u124 (R Z3102 u108 108) 124),Z4596⟩,⟨⟨Z1349,Z6813,Z1349,Z1349⟩,(R u109 Z2314 109),Z3574,Z5126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5419 u86 86) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1409,(R Z6862 u64 64),Z1409,Z1409⟩,(R u62 (R u45 Z2337 45) 62),Z3649⟩,⟨⟨(R Z270 u8 8),Z5616,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2556 113),(R Z4062 u86 86)⟩,⟨⟨Z546,(R Z6168 u64 64),Z546,Z546⟩,⟨(R Z1865 u108 108),(R (R Z7463 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4426 u96 96)⟩,⟨⟨(R u84 Z1017 84),Z6584,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2158,(R (R Z7781 u64 64) u108 108),Z2158,Z2158⟩,(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5458 u86 86) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6970 u64 64),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3739⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5697,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1749,Z7375,Z1749,Z1749⟩,(R u113 Z2612 113),Z4100⟩,⟨⟨Z575,Z6284,Z575,Z575⟩,⟨Z1961,(R (R Z7484 u16 16) u80 80),Z1961,Z1961⟩,(R u124 Z2988 124),Z4490⟩,⟨⟨(R u29 Z1051 29),Z6668,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2198,Z7843,Z2198,Z2198⟩,Z3451,Z4982⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5512 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1492 93),Z7105,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2505 49),Z3827⟩,⟨⟨Z477,Z5760,Z477,Z477⟩,⟨Z1815,(R (R Z7409 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2708 113),Z4155⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6398 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z7696 u64 64),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z3079 124),(R Z4550 u96 96)⟩,⟨⟨Z1304,(R (R Z6782 u16 16) u80 80),Z1304,Z1304⟩,Z2247,Z3498,(R (R Z5088 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5550 u87 87),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1532 93),(R (R Z7197 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2523 49),Z3876⟩,⟨⟨Z505,Z6000,Z505,Z505⟩,⟨Z1832,(R (R (R Z7446 u16 16) u80 80) u108 108),Z1832,Z1832⟩,(R u56 (R u39 Z2790 39) 56),(R Z4320 u86 86)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6508 u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7741 u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u109 (R u93 Z3150 93) 109),Z4603⟩,⟨⟨Z1355,Z6834,Z1355,Z1355⟩,(R u109 Z2318 109),Z3585,(R Z5139 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18151 ok18151)
