import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 738672807629848598) (lf 57349)) (node (lf 127005338443943) (lf 123155772080156) (lf 127005338443943) (lf 127005338443943)) (node (lf 125358017413317) (lf 1135002771931168814) (lf 125358017413317) (lf 125358017413317)) (node (lf 59930162339885) (lf 137998641790996) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 4899020805) (lf 783712101566103580) (lf 1153052357631524902) (lf 4899020805)) (node (lf 130303739125925) (lf 7896071241543333707806) (lf 130303739125925) (lf 130303739125925)) (node (lf 1826959) (lf 9298023804341949300790) (lf 1826959) (lf 1826959)) (node (lf 132507192107241) (lf 1062940781927301158) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171597) (lf 98966985932852) (lf 1171597) (lf 1171597)) (node (lf 7852171285) (lf 9371765736944066543656) (lf 7852171285) (lf 7852171285)) (node (lf 15101305037) (lf 1135019264605585484) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131228) (lf 129756868862060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1279038238836817932) (lf 6641602571436743295004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1400987) (lf 8855337969871575646252) (lf 1400987) (lf 1400987)) (node (lf 7852564549) (lf 138003205914632) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 1153049057083326472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204359) (lf 3260771) (lf 9076861016248450646038) (lf 1204359)) (node (lf 3288670247) (lf 8855193846986918133790) (lf 3288670247) (lf 3288670247)) (node (lf 44535120437257) (lf 7527091336166825705524) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057627309) (lf 1130494776001740822) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7453250302387237781643) (lf 810737553727979550) (lf 1071984262045827120) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1080950779504394270) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 8855446061760190873654) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 127553751547952) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3557007381) (lf 12886237248) (lf 3557007381) (lf 3557007381)) (node (lf 3691307031) (lf 1008898681950863400) (lf 3691307031) (lf 3691307031)) (node (lf 1827031) (lf 1135024762163740756) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 140753058881640) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1302685) (lf 95667980976156) (lf 1302685) (lf 1302685)) (node (lf 12953559213) (lf 123156845821996) (lf 12953559213) (lf 12953559213)) (node (lf 7986815079) (lf 738675560435449868) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 1153029266142167052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 1098968476816900132) (lf 4630814725)) (node (lf 92919941079177) (lf 6641611579735509680158) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 109963242962996) (lf 15772262603) (lf 15772262603)) (node (lf 13503521126143666995246) (lf 140747891458070) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479093899) (lf 918826688060915747) (lf 140751985475652) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 139648580960286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564384919) (lf 963875879145603136) (lf 14564384919) (lf 14564384919)) (node (lf 69826975162455) (lf 138003206406212) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3691241495) (lf 15033172035) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220062870) (lf 7379481350381815316524) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17248821469) (lf 9372026971011221946454) (lf 17248821469) (lf 17248821469)) (node (lf 1157564758318907584) (lf 666607517010395144) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1351717) (lf 7896026204447548293148) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 9371756733043346669614) (lf 8523341879) (lf 8523341879)) (node (lf 13282160193960349040712) (lf 1098963530625744908) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 972885281181564942) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 9076861023945032040484) (lf 1543626759)) (node (lf 15772016811) (lf 810734799982854174) (lf 15772016811) (lf 15772016811)) (node (lf 12249124497688531386380) (lf 9371909858729212428340) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 140203773452463) (lf 1130533259848810532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215988393071165446) (lf 1008900880973791267) (lf 140753326932048) (lf 1215988393071165446)) (node (lf 3691421747) (lf 7895990182247599030312) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844098957338) (lf 918844280784126024) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 9372058511608756486326) (lf 14496522320) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 8264852999531353325596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 9371756731943835041836) (lf 516139) (lf 516139)) (node (lf 1876131) (lf 698136016694919176) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 1153012773199069192) (lf 3383707) (lf 3383707))) (node (node (lf 6641602578041397330052) (lf 918820091528314908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592305) (lf 9298023799943902789678) (lf 4362592305) (lf 4362592305)) (node (lf 1080992019110232232) (lf 138003205963790) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195205) (lf 1062930883168043028) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3440987) (lf 82468741185558) (lf 548869)) (node (lf 100617059360903) (lf 9372026939125384740892) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358017388676) (lf 117659421818926) (lf 125358017388676) (lf 125358017388676)) (node (lf 110016382146554406048989228) (lf 85222083919892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11342520453) (lf 864780749122306076) (lf 14496170032) (lf 11342520453)) (node (lf 846771849111306380) (lf 9298023791147809767454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843418185) (lf 8265060179407863906358) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124990184) (lf 1098969578946330662) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1204243) (lf 1135006073083625524) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 8855301938875533361192) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353181) (lf 9371909871923351961676) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 138005085618292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14832345237) (lf 7895981168451274506268) (lf 14832345237) (lf 14832345237)) (node (lf 1548349) (lf 8265060173910305767468) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1130533257969762312) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 1153055654153191432) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3211625) (lf 1153056754604359702) (lf 1335443)) (node (lf 7046766631) (lf 6420241643651337650206) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 9297978767246163886132) (lf 15638012101) (lf 15638012101)) (node (lf 139104127393965) (lf 882790749182656534) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 24740957888517) (lf 86867056287774) (lf 1108015258624950320) (lf 24740957888517)) (node (lf 91276186993368266130636814) (lf 8265105202209998159902) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 131953610063926) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 130852286480432) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 1080973872671359048) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 8855401018067335692328) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826975) (lf 1135030259721961556) (lf 1826975) (lf 1826975)) (node (lf 141304359002353) (lf 1130537662727225452) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1581213) (lf 7084360458003596869660) (lf 1581213) (lf 1581213)) (node (lf 12685058205) (lf 9372026947921477763116) (lf 12685058205) (lf 12685058205)) (node (lf 7986798631) (lf 137998104920076) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 1062968268711362572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 972885282657959972) (lf 13221568645)) (node (lf 92919873962120) (lf 7527055295275178770462) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772246155) (lf 8855355988668131672116) (lf 15772246155) (lf 15772246155)) (node (lf 16175194347) (lf 137999715532836) (lf 16175194347) (lf 16175194347))) (node (node (lf 11611119757) (lf 1080956280485314600) (lf 1153055658179723332) (lf 11611119757)) (node (lf 35737416622121) (lf 7379472340983537303592) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967038103) (lf 8265105220901695832128) (lf 14967038103) (lf 14967038103)) (node (lf 140204310421719) (lf 1130533261996294212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832447049751) (lf 17046986878) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362526761) (lf 95669054717996) (lf 4362526761) (lf 4362526761)) (node (lf 876645) (lf 131956428636256) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 972859992011096072) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 9371765730346996776988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 819750795330633774) (lf 12953575607) (lf 12953575607)) (node (lf 13282160193960348811304) (lf 698140415144149006) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277113) (lf 1044953870336065550) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 1071947978161651750) (lf 9597689991)) (node (lf 59926403964941) (lf 98966650126366) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 9371954894725486215220) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 140748495478820) (lf 1974385) (lf 1974385))) (node (node (lf 10671480971) (lf 1135001675037114412) (lf 1099005866923688040) (lf 10671480971)) (node (lf 12282405043) (lf 9371729708147047514152) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 13422461000) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 129752774836304) (lf 2089211) (lf 2089211))) (node (node (lf 188437) (lf 9371657643955939688476) (lf 188437) (lf 188437)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 1130493675550572552) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 140746615554056) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 9298077833243826683932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441922748) (lf 8265042160611307880494) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726091) (lf 1130533258372415502) (lf 15906726091) (lf 15906726091)) (node (lf 3391821) (lf 118757188567060) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 140747555078166) (lf 286731)) (node (lf 8486285992611741450374) (lf 6346436652957855711262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909065) (lf 123156980039726) (lf 15503909065) (lf 15503909065)) (node (lf 139104127639757) (lf 1044920335634071572) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900812293645844612) (lf 85767544659996) (lf 134148203872304) (lf 900812293645844612)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513271052884082760) (lf 12214501430) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1990771) (lf 140748629696550) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 900819991971561526) (lf 14161191059) (lf 14161191059)) (node (lf 846776247694688404) (lf 7896107275837910876200) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8523620447) (lf 9371954907919625748556) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 17181638779) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960965571011592206) (lf 6715398554930970476572) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389140541) (lf 11543412780) (lf 8389140541) (lf 8389140541)) (node (lf 15906676933) (lf 1130537656016338952) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 738667307924226060) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3342697) (lf 8560036937906308562980) (lf 1409359877)) (node (lf 57727649128485) (lf 7379472335485979164702) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 7896071253637961613364) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368015970476) (lf 138003206029334) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887652997285959254020) (lf 10603749406) (lf 140753863868464) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 9371909846634584522782) (lf 131403384971431) (lf 131403384971431)) (node (lf 1531287650685190164) (lf 9372080996614564446262) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 138554908754148) (lf 138005219033136) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 13690830883) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642742935) (lf 9298167911833444024360) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818512) (lf 16912449620) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358904001) (lf 1130538762238869612) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 303139) (lf 8264952078723155656732) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 6715425586424339398702) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 137998105182220) (lf 15638257831) (lf 15638257831)) (node (lf 3391789) (lf 738668407435853838) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 1071946878650286116) (lf 11074183301)) (node (lf 127554691580040) (lf 8855220868584682405918) (lf 127554691580040) (lf 127554691580040)) (node (lf 59928551710789) (lf 1008905279020630068) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192058031) (lf 90170356006948) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 810742494416699427) (lf 134154915053648) (lf 112710479093893)) (node (lf 62125695672361) (lf 8855211866882985787432) (lf 62125695672361) (lf 62125695672361)) (node (lf 123159866687688) (lf 9371909865326282195008) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 1130537660042870852) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145171) (lf 6346391615862070296604) (lf 118209782145171) (lf 118209782145171)) (node (lf 532533) (lf 7379508371979579588652) (lf 532533) (lf 532533)) (node (lf 843843) (lf 139653010145376) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 738665111048454152) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 8265006121918684200988) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 100067235512366) (lf 12819292335) (lf 12819292335)) (node (lf 132506789388489) (lf 1130494775464869902) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 1153052356020912142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 118758396526630) (lf 10134610055)) (node (lf 59926403915789) (lf 8264961087021922041886) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 138550545711156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 882796796832153638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171591) (lf 864786796906020910) (lf 140753864687732) (lf 1171591)) (node (lf 16308953267) (lf 8264952085320225423400) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 9371954905720602493000) (lf 2056415) (lf 2056415)) (node (lf 1711436586065756268) (lf 134150821412944) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269787) (lf 7527028272577902870556) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 9371765739143089799212) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 137997836484616) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1062924286098538504) (lf 3244301) (lf 3244301))) (node (node (lf 56628003266567) (lf 10469670940) (lf 56628003266567) (lf 56628003266567)) (node (lf 1613893) (lf 8265060175009817395246) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1130538755930636302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244369) (lf 1071975468502990868) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 140747555340310) (lf 1138821)) (node (lf 26940786663461) (lf 7527028273677414498334) (lf 26940786663461) (lf 26940786663461)) (node (lf 1892487) (lf 138550143057966) (lf 1892487) (lf 1892487)) (node (lf 132507057823949) (lf 1071941933398343700) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476770955) (lf 10940022812) (lf 130856380121136) (lf 11476770955)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 8855401025763917086774) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 10402529328) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 105558753960000) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 8855355982071061905448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523603999) (lf 139651667968076) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953151) (lf 1071984265065775208) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12819095703) (lf 783712102706954268) (lf 12819095703) (lf 12819095703)) (node (lf 4094009373) (lf 117659287601196) (lf 4094009373) (lf 4094009373)) (node (lf 15369543845) (lf 140754333794312) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 76971183046668) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3342701) (lf 118758262046756) (lf 2483134469)) (node (lf 3288670217) (lf 8855211861385427648542) (lf 3288670217) (lf 3288670217)) (node (lf 128107668906121) (lf 9298023803242437673012) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574823) (lf 1130533258909286422) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9887797121271134789636) (lf 783718705078321192) (lf 1044953873959944260) (lf 9887797121271134789636)) (node (lf 855780147877691534) (lf 9371954882630858309662) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1540295950055694358) (lf 7896125303430559924288) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 138554908639412) (lf 107762542051396) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 98966516703364) (lf 139646433132611) (lf 98966516703364) (lf 98966516703364)) (node (lf 855784546461073558) (lf 139649252048936) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101321433) (lf 123159664394326) (lf 15101321433) (lf 15101321433)) (node (lf 141303419248833) (lf 140754334695542) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1351843) (lf 9371756723147742019612) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 2023655) (lf 1130531059214909452) (lf 2023655) (lf 2023655)) (node (lf 3457327) (lf 1153012773601722382) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1044953871812460580) (lf 1105927)) (node (lf 11745468587) (lf 6715425577628246376478) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 138003206144036) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1071984262045827152) (lf 1171471)) (node (lf 11216124826914795126824) (lf 6715398561528040243240) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15034163400) (lf 9372026958916594040896) (lf 15034163400) (lf 15034163400)) (node (lf 1144050111280365750) (lf 140750642962500) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145159) (lf 7084261378811794538524) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 106994141370981130044981282) (lf 139654889193596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 747672308155727880) (lf 3482023) (lf 3482023))) (node (node (lf 125905424130181) (lf 7527172387765978988572) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325167) (lf 864786791604420654) (lf 17114325167) (lf 17114325167)) (node (lf 1080992019110461640) (lf 1130511268139532302) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473729) (lf 738671705970737172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 774708756574732316) (lf 1071975469710950438) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 9371765731446508404766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1958091) (lf 7896071254737473241142) (lf 1958091) (lf 1958091)) (node (lf 62129722695729) (lf 118758397141030) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222795) (lf 1080959579020197934) (lf 1153051262549065832) (lf 11745222795)) (node (lf 64324987412517) (lf 7379517376979811090472) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728667) (lf 139651399532616) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 17181139024) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1302683) (lf 8855193845887406506012) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 105564659515436) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 85221278613512) (lf 7047258149) (lf 7047258149)) (node (lf 3260687) (lf 1071975467697684488) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120682653817520134) (lf 117658213859356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 9371864819434403758126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727060930637) (lf 1130493676355878932) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424597) (lf 1153049057888632852) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 1153011674626949142) (lf 90117)) (node (lf 100616656707719) (lf 9371954881531346681884) (lf 100616656707719) (lf 100616656707719)) (node (lf 112163609419908) (lf 1144009971320127534) (lf 112163609419908) (lf 112163609419908)) (node (lf 68726792233005) (lf 882786895388696596) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205152082650513412) (lf 810733698323603484) (lf 118760409694256) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 8265006123018195828766) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958031) (lf 9371810780636921724982) (lf 1958031) (lf 1958031)) (node (lf 141303419363565) (lf 1130533259983028262) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1171593) (lf 1008905283517022260) (lf 1171593) (lf 1171593)) (node (lf 64324987297813) (lf 7379562412976084877352) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980386013) (lf 8265105227498765598796) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131196) (lf 138004548747372) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1279055281468424212) (lf 6715389547731715719196) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 2056363) (lf 109962706092076) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 1044920334828765192) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9076861008551869251592) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335431) (lf 3309923) (lf 1153051257046138902) (lf 1335431)) (node (lf 26940786663433) (lf 92369580261406) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590605) (lf 85222217875478) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 810734798842003486) (lf 1099005860212703280) (lf 1155085)) (node (lf 61026049810447) (lf 10603888670) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309182611) (lf 123157516910646) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 138004279394352) (lf 2007157) (lf 2007157))) (node (node (lf 5704491029) (lf 12885450816) (lf 5704491029) (lf 5704491029)) (node (lf 7986405415) (lf 11274977320) (lf 7986405415) (lf 7986405415)) (node (lf 17114587351) (lf 1144031961552699476) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 140754334580840) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100797085) (lf 9297942725255005323292) (lf 15100797085) (lf 15100797085)) (node (lf 12953559197) (lf 9298167914032467279916) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 747682759690207244) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 118756651696140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 1107975676205858852) (lf 9463472261)) (node (lf 128104447402149) (lf 6715398556030482104350) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 9298059832039456702516) (lf 13758980235) (lf 13758980235)) (node (lf 13503584177088541573166) (lf 140754333909014) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10537246853) (lf 918826693899681832) (lf 1153049061109858372) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 9372080983420424912926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415255) (lf 1008911876090396736) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975162423) (lf 1044942876092203076) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5838725143) (lf 1135030259721961507) (lf 5838725143) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 7527055302971760164908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821465) (lf 138552827412566) (lf 17248821465) (lf 17248821465)) (node (lf 1157563658807279808) (lf 972858892499451912) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 29140078370853) (lf 8264961085922410414108) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228243487) (lf 7084369475098456277038) (lf 4228243487) (lf 4228243487)) (node (lf 13282160193960349040680) (lf 1130537656284774412) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195187) (lf 118756785913870) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 91264834207782) (lf 2617368583)) (node (lf 15771984011) (lf 7896017198347805163550) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 8855446060660679245876) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 1071946881670430756) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215997189164187654) (lf 1080958479508570156) (lf 140753863868496) (lf 1215997189164187654)) (node (lf 3557187603) (lf 8264925063722461151272) (lf 3557187603) (lf 3557187603)) (node (lf 1827037) (lf 8855355999663247949896) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 16846094416) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851398) (lf 8855148809891132719132) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516123) (lf 7084369473998944649260) (lf 516123) (lf 516123)) (node (lf 1925351) (lf 698139315229851656) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 74772159791112) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855906) (lf 7896125283639350624284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702576) (lf 9371810776238875213870) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1080992018976014504) (lf 1044920335231418382) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3227973) (lf 1098959680723877908) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 90119) (lf 3318163) (lf 118757322522646) (lf 90119)) (node (lf 127005875364007) (lf 138548935098396) (lf 127005875364007) (lf 127005875364007)) (node (lf 1761481) (lf 9298122879135705120814) (lf 1761481) (lf 1761481)) (node (lf 139104396091627) (lf 137998642053140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 864776894858919964) (lf 127550328799280) (lf 13490004101)) (node (lf 1062952877763674276) (lf 9371810767442782191646) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192781) (lf 112162400469046) (lf 62128917192781) (lf 62128917192781)) (node (lf 140753663541484) (lf 1130537658029604902) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1543675923) (lf 1135006070465912884) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232406172) (lf 8855446073854818779212) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2089087) (lf 138005219836022) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 8855211860285916020764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 8855355984270085161004) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 1071941932593037320) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 1153056753664835592) (lf 3359007) (lf 3359007)))) (node (node (node (lf 729663413244969092) (lf 3228009) (lf 747687701318516772) (lf 729663413244969092)) (node (lf 57727112241161) (lf 6641602572536254922782) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 9371765743541136310324) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167116) (lf 1130511268676403222) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42333143932933) (lf 963857187447791646) (lf 140753326932016) (lf 42333143932933)) (node (lf 91277957943850287122169894) (lf 8855401012569777553438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1531287650685304900) (lf 9372026953419035902006) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 13724904574675183108148) (lf 138004682096688) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339626131) (lf 13423108168) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 117659019165736) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587295) (lf 1144037459110920276) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002337) (lf 1108015258624950299) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1843357) (lf 7379508363183486566428) (lf 1843357) (lf 1843357)) (node (lf 16980091061) (lf 138550008840236) (lf 16980091061) (lf 16980091061)) (node (lf 16040927463) (lf 882790748511567884) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 140751985016844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 118758262308900) (lf 10000375941)) (node (lf 127554691580068) (lf 783713202218582046) (lf 127554691580068) (lf 127554691580068)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 882795697320525860) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13758603405) (lf 11275624488) (lf 127557845188688) (lf 13758603405)) (node (lf 62125695688745) (lf 7527046293573482151976) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650839) (lf 8855401031261475225664) (lf 16577650839) (lf 16577650839)) (node (lf 140204310421687) (lf 1071964473856475204) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517546408279781031942) (lf 17046683715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532535) (lf 9371729710346070769708) (lf 532535) (lf 532535)) (node (lf 942181) (lf 9298240000213807661152) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 1153003977105915912) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 7527136358968959959068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 7896026214343152943150) (lf 12953575599) (lf 12953575599)) (node (lf 13282160193960214593576) (lf 1130485979371716622) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359035) (lf 1071975468100337678) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 1107976775717486630) (lf 10134560903)) (node (lf 26941055082509) (lf 9297969747952281223198) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 131953475846196) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 140754334023716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 810743593928343587) (lf 140753059381352) (lf 11745222795)) (node (lf 12148170899) (lf 6715425583125804515368) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 117661166649416) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 138004547862608) (lf 2056435) (lf 2056435))) (node (node (lf 188425) (lf 6420223628153316507676) (lf 188425) (lf 188425)) (node (lf 1548467) (lf 8855256905078282829868) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 747682759421771784) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 972885280778911752) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 963856087936303132) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 8855337970971087274030) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 1071941932995690510) (lf 15906726059) (lf 15906726059)) (node (lf 3457357) (lf 1098959680724140052) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 972885281718435862) (lf 548883)) (node (lf 8486322021408760414342) (lf 6420223629252828135454) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052487) (lf 9298167915131978907694) (lf 14430052487) (lf 14430052487)) (node (lf 139104127639725) (lf 1130531059751780372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 963856087936163868) (lf 17180524592) (lf 1006739467)) (node (lf 1062952877763625100) (lf 9371846796239801221150) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890756684) (lf 1135007169977679926) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7986913395) (lf 140754334040102) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 1008906378532012067) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 8855337967672552390696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510338079) (lf 131955086458956) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 17181925592) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 7084333436405832597532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 1135001672419541036) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 1107970729612066824) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 738667310071709708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3195245) (lf 1153012775078117412) (lf 2483101701)) (node (lf 2751766537) (lf 7527046288075924013086) (lf 2751766537) (lf 2751766537)) (node (lf 128107668906181) (lf 8265006135112823734324) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298226494919463764140) (lf 1044920335768289302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9887797112474035109892) (lf 1134993975838007326) (lf 140753998102576) (lf 9887797112474035109892)) (node (lf 131403384971407) (lf 8855446048566051340318) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 17181138992) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 98966516703378) (lf 1335380) (lf 98966516703378) (lf 98966516703378)) (node (lf 135802505322663) (lf 9371954888128416448552) (lf 135802505322663) (lf 135802505322663)) (node (lf 23623114846) (lf 17046683732) (lf 23623114846) (lf 23623114846)) (node (lf 141304224686305) (lf 1099009161364930670) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 319523) (lf 8855247889082935050268) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 16577847527) (lf 118757658820620) (lf 16577847527) (lf 16577847527)) (node (lf 3457325) (lf 738668409583337486) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 1098968476817162276) (lf 13221666949)) (node (lf 127554691563656) (lf 95668115193886) (lf 127554691563656) (lf 127554691563656)) (node (lf 42336231399437) (lf 1080962874132299828) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114734831) (lf 90168208523300) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552835717) (lf 810742501865848876) (lf 135254426697808) (lf 112711552835717)) (node (lf 62126769446957) (lf 94569274638376) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034163414) (lf 123158187999296) (lf 15034163414) (lf 15034163414)) (node (lf 140204310192311) (lf 1107993270875504708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488007) (lf 6420178592157042720796) (lf 100615985488007) (lf 100615985488007)) (node (lf 434217) (lf 7527082324569524437036) (lf 434217) (lf 434217)) (node (lf 942187) (lf 9372081019704308629600) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 972867688592605192) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 105563585773596) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 9297978763947629002798) (lf 12819292319) (lf 12819292319)) (node (lf 132506789388457) (lf 85221681004558) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 675621313334919188) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 1071947978161913894) (lf 11208351879)) (node (lf 90671650296583557193433100) (lf 8855256897381701435422) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472097464460) (lf 139650057355316) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856913457) (lf 1130511269750145062) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11745353871) (lf 900815587817930787) (lf 140753998905462) (lf 11745353871)) (node (lf 16308920467) (lf 8855247895680004816936) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 131954818023496) (lf 1826971) (lf 1826971)) (node (lf 1711436586065756220) (lf 138005084799056) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 237595) (lf 756690504942682140) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 7896071249239915102252) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 882780298318929928) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 140746615816200) (lf 3162383) (lf 3162383))) (node (node (lf 88858040197222780681601030) (lf 1144000075715477532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 8855355985369596788782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 140747891392526) (lf 1941613) (lf 1941613)) (node (lf 3293521) (lf 1098997066267262996) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1044953870872936470) (lf 1204357)) (node (lf 2751782949) (lf 756691604454309918) (lf 2751782949) (lf 2751782949)) (node (lf 126458200129670) (lf 139649654702126) (lf 126458200129670) (lf 126458200129670)) (node (lf 132507057823917) (lf 1130537656821645332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624254603) (lf 10469531676) (lf 134154915053616) (lf 13624254603)) (node (lf 61026184060967) (lf 9298077834343338311710) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 117659958689846) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 16844980272) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329107) (lf 963875879145439267) (lf 1946329107) (lf 1946329107)) (node (lf 1098981675319459988) (lf 112161460944936) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101321431) (lf 1008923970718318676) (lf 15101321431) (lf 15101321431)) (node (lf 141304358887647) (lf 1130534363923857512) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966579351) (lf 7895990175650529263644) (lf 14966579351) (lf 14966579351)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041038983332) (lf 698136016963354636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227941) (lf 118756651433996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 1044925280483147812) (lf 4630618117)) (node (lf 7046832169) (lf 94568603549726) (lf 7046832169) (lf 7046832169)) (node (lf 1044953874296242312) (lf 9371810779537410097204) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574767) (lf 1071941933532561430) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537246859) (lf 810740302842593320) (lf 1062968272469459012) (lf 10537246859)) (node (lf 1071961176664260774) (lf 131951999451166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384979) (lf 8265060184905422045248) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 138001863278660) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 9372080988917983051816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821471) (lf 9371954913417183887446) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124345056) (lf 972854494452875272) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1368227) (lf 7084369465202851627036) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 8855247898978539700270) (lf 8523358271) (lf 8523358271)) (node (lf 16577781927) (lf 1062934733606715404) (lf 16577781927) (lf 16577781927)) (node (lf 3178801) (lf 78070694674446) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1062968270321975332) (lf 1006706695)) (node (lf 11611234443) (lf 7084360459103108497438) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 8855401024664405458996) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 1044925283906158628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25840603750411) (lf 900814494413422636) (lf 140753058463824) (lf 25840603750411)) (node (lf 11216124835161333678120) (lf 7084333443002902364200) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 778323) (lf 138551351017536) (lf 778323) (lf 778323)) (node (lf 1144050111280234678) (lf 140750642700356) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 819742003734659206) (lf 7526983236581629083676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499755) (lf 8855247897879028072492) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 10402881584) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 747672310303211528) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 900805693018800156) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325151) (lf 7896071250339426730030) (lf 17114325151) (lf 17114325151)) (node (lf 1080992019110461608) (lf 85221681266702) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3506497) (lf 738671708118220820) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 774704902311346204) (lf 140751985229862) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 7379562407478526738462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663119) (lf 8265006136212335362102) (lf 1663119) (lf 1663119)) (node (lf 62129722499121) (lf 138003206160422) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11745222791) (lf 11678277678) (lf 1153052362060709992) (lf 11745222791)) (node (lf 4094074917) (lf 8264961092519480180776) (lf 4094074917) (lf 4094074917)) (node (lf 2056395) (lf 963882476215369804) (lf 2056395) (lf 2056395)) (node (lf 141304224719037) (lf 17181925456) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269907) (lf 92369446043676) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 9371810775139363586092) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 137997836746760) (lf 7852630117) (lf 7852630117)) (node (lf 3326231) (lf 1098997065461956616) (lf 3326231) (lf 3326231))) (node (node (lf 88859811120685952352403462) (lf 9298122869240100470812) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 963865983540953134) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930605) (lf 747682760227078164) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539285) (lf 9076861015148939018260) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 747680004737122326) (lf 155653)) (node (lf 127005875314855) (lf 131951865233436) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649892996) (lf 8265105211006091182126) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 110016824881924623630630988) (lf 882790749048438804) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11342520455) (lf 810737553593761820) (lf 1071964470836232240) (lf 11342520455)) (node (lf 130304812884133) (lf 8855301933377975222302) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783528078) (lf 8855337975369133785142) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419363561) (lf 1071947981182058534) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1155209) (lf 12080021539) (lf 1155209) (lf 1155209)) (node (lf 99517816152213) (lf 7896071247040891846696) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353229) (lf 117661435084876) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345000124) (lf 130856380489838) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1279055281468424204) (lf 7084324429206577840156) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 2056347) (lf 9371846803936382615596) (lf 2056347) (lf 2056347)) (node (lf 6778560549) (lf 1130531058946473992) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 1153051256106614792) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204363) (lf 3342691) (lf 1153052356557783062) (lf 1204363)) (node (lf 57727649128487) (lf 9297915704756752678942) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 8855256909476329340980) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590573) (lf 137998776008726) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 24740957888523) (lf 819741998096760862) (lf 140753058463792) (lf 24740957888523)) (node (lf 34637770711055) (lf 1134993975838146590) (lf 34637770711055) (lf 34637770711055)) (node (lf 133055269986450) (lf 9298167919530025418806) (lf 133055269986450) (lf 133055269986450)) (node (lf 68727329415253) (lf 129752774836272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704687637) (lf 1135012670153392192) (lf 5704687637) (lf 5704687637)) (node (lf 7986405399) (lf 1134999473396285480) (lf 7986405399) (lf 7986405399)) (node (lf 14967038111) (lf 1080987063388209236) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 1071986464089030764) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1581215) (lf 9371729701549977747484) (lf 1581215) (lf 1581215)) (node (lf 16980123837) (lf 9371954890327439704108) (lf 16980123837) (lf 16980123837)) (node (lf 7986864231) (lf 1130494775330652172) (lf 7986864231) (lf 7986864231)) (node (lf 3211559) (lf 1062926485121794060) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 140748494602276) (lf 10000343173)) (node (lf 128104447402121) (lf 7084333437505344225310) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925323) (lf 918833285667848244) (lf 1925323) (lf 1925323)) (node (lf 13503584177088541540398) (lf 747687708499165220) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 11610988677) (lf 1008898681950502947) (lf 9076861041537218084932) (lf 11610988677)) (node (lf 35737416622125) (lf 6420241649148895789096) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577650899) (lf 12885590080) (lf 16577650899) (lf 16577650899)) (node (lf 69826975031351) (lf 1130531062973005892) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 16912769148) (lf 5838921751) (lf 5838921751)) (node (lf 4362526773) (lf 7895990184446622285868) (lf 4362526773) (lf 4362526773)) (node (lf 1153045214564942040) (lf 139652339056726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1153002877594271752) (lf 3162371) (lf 3162371))) (node (node (lf 29140078338053) (lf 100066027552796) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 7379517380278345973806) (lf 8523341871) (lf 8523341871)) (node (lf 108807456308923179341512744) (lf 1107970729880502284) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277107) (lf 1071934784022380558) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 118758396264486) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 8264952079822667284510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 123157382692916) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718383) (lf 1130537657895387172) (lf 17114718383) (lf 17114718383))) (node (node (lf 1215997190170861578) (lf 11543085091) (lf 1062977069904658536) (lf 1215997190170861578)) (node (lf 7717953587) (lf 95668786282536) (lf 7717953587) (lf 7717953587)) (node (lf 1810643) (lf 112163608428616) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 127553751547984) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551422750854) (lf 86871887822876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 819749695819005996) (lf 1007679) (lf 1007679)) (node (lf 1990887) (lf 698140414741495816) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 118756382998536) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 8855355975473992138780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559295) (lf 7527172397661583638574) (lf 17248559295) (lf 17248559295)) (node (lf 7449976939) (lf 1130531059349127182) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 140747420860436) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 1062931982679670806) (lf 548871)) (node (lf 127005875298439) (lf 139648446742556) (lf 127005875298439) (lf 127005875298439)) (node (lf 1892553) (lf 9371909855430677545006) (lf 1892553) (lf 1892553)) (node (lf 132507057873101) (lf 118757658886164) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 110512261111941) (lf 900805692213452828) (lf 129749620490288) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 7527172388865490616350) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 1008906378532257846) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541480) (lf 1107976778201088038) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 864791188308672547) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 9371810772940340330536) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826911) (lf 123158993305676) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 17181638683) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 94568469331996) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 112161729380396) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 1130534357481406472) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 972858892767887372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3260777) (lf 747687703466000420) (lf 1089541)) (node (lf 3288670245) (lf 6715389548831227346974) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 7527136372163099492404) (lf 15638143177) (lf 15638143177)) (node (lf 9298240007368016167084) (lf 85222218137622) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217674757) (lf 1008893184392585246) (lf 1099009158747635760) (lf 42334217674757)) (node (lf 91277957943850287122169870) (lf 117658348077086) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1531270608053633044) (lf 138550679928886) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139104664576181) (lf 138005084799024) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626117) (lf 13422362691) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 9298122875837170237480) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 16107044948) (lf 1843297) (lf 1843297)) (node (lf 141304359002305) (lf 1108015261108060268) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1843393) (lf 7527082315773431414812) (lf 1843393) (lf 1843393)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 1130511268005314572) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 9076861010750892507148) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3162487) (lf 1044925280483409956) (lf 11074117765)) (node (lf 1044928033423917192) (lf 7895990176750040891422) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921925) (lf 9298077846437966217268) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735783) (lf 1130511269615927332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758734477) (lf 1144006675268616232) (lf 129756868477008) (lf 13758734477)) (node (lf 62126769446959) (lf 774711500521963560) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571222) (lf 117660629778496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 1130534361507938372) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488019) (lf 1144052852273938499) (lf 100615985488019) (lf 100615985488019)) (node (lf 450601) (lf 6715425585324827770924) (lf 450601) (lf 450601)) (node (lf 827459) (lf 9372026976508780085344) (lf 827459) (lf 827459)) (node (lf 3227907) (lf 6125057697579801018376) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414894044026257412) (lf 864776895999770652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 8264961095818015064110) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404873) (lf 738675560569667598) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391803) (lf 140751985033230) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 140748628820006) (lf 11208302727)) (node (lf 59926672416805) (lf 9371756724247253647390) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 9298239976024551850036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 91269867372582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171595) (lf 819750793317302307) (lf 1108015265201700972) (lf 1171595)) (node (lf 16308936883) (lf 7379508369780556333096) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 9371909869724328706120) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 130852286480464) (lf 2056427) (lf 2056427))) (node (node (lf 172041) (lf 6641584557038233780252) (lf 172041) (lf 172041)) (node (lf 1548459) (lf 100067101294636) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 1130494775062216712) (lf 1990819) (lf 1990819)) (node (lf 3178765) (lf 1153029265873731592) (lf 3178765) (lf 3178765))) (node (node (lf 30239724216359) (lf 1008892084881096732) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 109962840309806) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 1130534357884059662) (lf 16040943819) (lf 16040943819)) (node (lf 3178833) (lf 140747421122580) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1153029266813255702) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 6641584558137745408030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1892567) (lf 9371954891426951331886) (lf 1892567) (lf 1892567)) (node (lf 130307900154029) (lf 1062934734143586324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885804043) (lf 1008892084880957468) (lf 127557845188656) (lf 2885804043)) (node (lf 1433647) (lf 7896125284738862252062) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756680) (lf 1144014369366638646) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7986896947) (lf 107762541953072) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574676) (lf 109962437656616) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8523604055) (lf 9298239989218691383372) (lf 8523604055) (lf 8523604055)) (node (lf 141304358953199) (lf 1062977065811017832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399822) (lf 7379481341585722294300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 1144008871808499756) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 1130538755527983112) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 972867688861040652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 882795691481890852) (lf 4630585349)) (node (lf 7046766629) (lf 7895981169550786134046) (lf 7046766629) (lf 7046766629)) (node (lf 119310502109321) (lf 8855301945472603127860) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298240007367613317292) (lf 1130531059885998102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887797121270128132100) (lf 774711497837576227) (lf 118760409792580) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 123155906297886) (lf 105015105872015) (lf 105015105872015)) (node (lf 1540282755446358038) (lf 109964048269376) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 138554908754100) (lf 17181925424) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 98966046916740) (lf 688195) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322647) (lf 131952670539816) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556818512) (lf 1144052852273938516) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304224686273) (lf 1130538762373087342) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 352291) (lf 98966515908636) (lf 352291) (lf 352291)) (node (lf 4362592311) (lf 810743596075876398) (lf 4362592311) (lf 4362592311)) (node (lf 1958119) (lf 138003205947404) (lf 1958119) (lf 1958119)) (node (lf 3359023) (lf 747675608838094862) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 1107975676206120996) (lf 13221798021)) (node (lf 1400875) (lf 9297942726354516951070) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 12080283700) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735727) (lf 137999715794980) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552966797) (lf 810742495423397932) (lf 17181638736) (lf 112711552966797)) (node (lf 62126769446953) (lf 9371720700947792756776) (lf 62126769446953) (lf 62126769446953)) (node (lf 14564376776) (lf 131954281152576) (lf 14564376776) (lf 14564376776)) (node (lf 135805189939383) (lf 1130538759554515012) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 6641539521041959993372) (lf 118208171532423) (lf 118208171532423)) (node (lf 532521) (lf 810742496564248620) (lf 532521) (lf 532521)) (node (lf 942147) (lf 138554572243056) (lf 942147) (lf 942147)) (node (lf 3416479) (lf 8560027915313891016712) (lf 3416479) (lf 3416479))) (node (node (lf 99517145063557) (lf 9298023790048298139676) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325175) (lf 9371765740242601426990) (lf 17114325175) (lf 17114325175)) (node (lf 128108474212521) (lf 137998239137806) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375425) (lf 972859992816402452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171591) (lf 711654507528044572) (lf 140748629082150) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 100066161770526) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 9372080995515052818484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 91269867634726) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302671) (lf 900815593925050414) (lf 8781713156148537688168) (lf 1302671)) (node (lf 1482805) (lf 98967321215016) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 9372026963314640552008) (lf 1728715) (lf 1728715)) (node (lf 1711436586065690684) (lf 135250333057104) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 253979) (lf 7895963154052764991516) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 8265006130714777223212) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 882790748243132424) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 1044953869933412360) (lf 3211535) (lf 3211535))) (node (node (lf 88859811120685952419553314) (lf 8265105201110486532124) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943860034904130) (lf 112161863598126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792478797) (lf 698140415546802196) (lf 68726792478797) (lf 68726792478797)) (node (lf 3342673) (lf 140751985082388) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 140751985098774) (lf 1335429)) (node (lf 22542605918217) (lf 7895963155152276619294) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 139104396091597) (lf 738675561106538518) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 1134992876326379548) (lf 17181638704) (lf 11476787339)) (node (lf 34637904994319) (lf 9371864810638310735902) (lf 34637904994319) (lf 34637904994319)) (node (lf 7718232147) (lf 9298122883533751631926) (lf 7718232147) (lf 7718232147)) (node (lf 16577880275) (lf 14496784432) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 1080969474624847936) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 9298077839840896450600) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 1080981565829988436) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 1130537662458789992) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819095695) (lf 8264925057125391384604) (lf 12819095695) (lf 12819095695)) (node (lf 8389107741) (lf 9371909854331165917228) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 698139315498287116) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 140746883989516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 1062939679261065252) (lf 2483200005)) (node (lf 57727649128457) (lf 9297933719155262193694) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 900818887158333492) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 1130534358420930582) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11610988683) (lf 864783498371137576) (lf 1071975471724216388) (lf 11610988683)) (node (lf 1071952929991475342) (lf 9298239963929923944478) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14967054551) (lf 112163071557696) (lf 14967054551) (lf 14967054551)) (node (lf 69826975260759) (lf 118760409694235) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 2080563219) (lf 1135024762163740739) (lf 2080563219) (lf 2080563219)) (node (lf 1107989974220161174) (lf 6641611587432091074604) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 141302345474265) (lf 131955757547606) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124345024) (lf 972855593964519432) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1400995) (lf 7379517370382741323804) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 98967723868206) (lf 4228309039) (lf 4228309039)) (node (lf 1892519) (lf 1071941932861472780) (lf 1892519) (lf 1892519)) (node (lf 3211569) (lf 118756785651726) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 140751985213476) (lf 1543577607)) (node (lf 15772000427) (lf 7379508364282998194206) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 117659824472116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 1130531060825522212) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603750407) (lf 918828892922937388) (lf 1071986461069115472) (lf 25840603750407)) (node (lf 11216124835161333661736) (lf 7379481348182792060968) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 778315) (lf 139650862661696) (lf 778315) (lf 778315)) (node (lf 1112522164304265398) (lf 14496170011) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 711654508668895260) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499739) (lf 98967589650476) (lf 499739) (lf 499739)) (node (lf 1925349) (lf 698134917183275016) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 972868788104249352) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 7896107269240841109532) (lf 125906229502117) (lf 125906229502117)) (node (lf 9371810785588483047582) (lf 8265006131814288850990) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8855486620552901755048) (lf 137998239399950) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522881) (lf 972867689397911572) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 783712100156727324) (lf 1153049059096592422) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 7527136360068471586846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681615) (lf 8855301946572114755638) (lf 16040681615) (lf 16040681615)) (node (lf 62129454063665) (lf 1044926383417786406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745353871) (lf 819754099167117364) (lf 9076870070726705397868) (lf 11745353871)) (node (lf 3557072917) (lf 100066832859176) (lf 3557072917) (lf 3557072917)) (node (lf 1663131) (lf 1008918473160163404) (lf 1663131) (lf 1663131)) (node (lf 141304224653501) (lf 127557845606504) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269899) (lf 9371702679952213475356) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 7527172396562072010796) (lf 1466523) (lf 1466523)) (node (lf 7315693637) (lf 118756382826504) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 1108004264716713992) (lf 3424537) (lf 3424537))) (node (node (lf 100617059377319) (lf 9371909845535072895004) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 1008901980485746734) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129722466349) (lf 1130494775867523092) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359063) (lf 1153051256911921172) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 1153012774138593302) (lf 286725)) (node (lf 127004935774343) (lf 9298239962830412316700) (lf 127004935774343) (lf 127004935774343)) (node (lf 125357748953220) (lf 8855401021365870575662) (lf 125357748953220) (lf 125357748953220)) (node (lf 110016824881924623630630956) (lf 1130511268542185492) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13490004103) (lf 819740898585133084) (lf 140750642249776) (lf 13490004103)) (node (lf 130303739076749) (lf 105563719991326) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 109963377180726) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347177) (lf 1130534359494672422) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9530605704) (lf 12080930868) (lf 9530605704) (lf 9530605704)) (node (lf 134702322573477) (lf 8265006128515753967656) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832738461) (lf 9298122895628379537484) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 138004682965102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537312397) (lf 7527046286976412385308) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 918828887621337132) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906709733) (lf 1062934733338279944) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 1153052355618258952) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335435) (lf 3178857) (lf 1153055655092715542) (lf 1335435)) (node (lf 2751782921) (lf 9371702681051725103134) (lf 2751782921) (lf 2751782921)) (node (lf 14564270277) (lf 100067638165556) (lf 14564270277) (lf 14564270277)) (node (lf 130307497500845) (lf 882787994900324374) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42333143932939) (lf 864777994370547742) (lf 1071986461069115440) (lf 42333143932939)) (node (lf 61026049777679) (lf 1144001175227105310) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 9371954895824997842998) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415221) (lf 138004547862576) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465157) (lf 1135012667535679552) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633258007) (lf 8265105207707556298792) (lf 65424633258007) (lf 65424633258007)) (node (lf 2089183) (lf 15033172052) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 1130534364192292972) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843359) (lf 6715425576528734748700) (lf 1843359) (lf 1843359)) (node (lf 12685058221) (lf 131952938975276) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 85221546786828) (lf 7449927719) (lf 7449927719)) (node (lf 3227943) (lf 1044953870201847820) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3178869) (lf 882795692287361060) (lf 11074084997)) (node (lf 128104447385737) (lf 7379481342685233922078) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663115) (lf 8265060178308352278580) (lf 1663115) (lf 1663115)) (node (lf 140203907735787) (lf 90170355744804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13758472325) (lf 1080956277062172707) (lf 1153051260133146692) (lf 13758472325)) (node (lf 62125695688749) (lf 6641602578033813061672) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134423) (lf 1144019866924777536) (lf 14430134423) (lf 14430134423)) (node (lf 13798700558169410289718) (lf 1062957274601717828) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327059) (lf 16912449603) (lf 30238650327059) (lf 30238650327059)) (node (lf 450613) (lf 8264925065921484406828) (lf 450613) (lf 450613)) (node (lf 843877) (lf 9372081014206750490710) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 675614716265152520) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 9297978754052024352796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 7527091332868290822190) (lf 8523341855) (lf 8523341855)) (node (lf 13282128667113555558440) (lf 698139315632504846) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178809) (lf 140747018469390) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9666265043505212620807) (lf 3506557) (lf 1044926379994775590) (lf 9666265043505212620807)) (node (lf 1417261) (lf 8855247890182446678046) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 9298167918430513791028) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762366017710) (lf 1107975678689460260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1215997190170861574) (lf 11544059948) (lf 1071984269159415912) (lf 1215997190170861574)) (node (lf 92487031301390908245950482) (lf 9297942731852075089960) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810635) (lf 9298077857433082495048) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 138004279394384) (lf 2072827) (lf 2072827))) (node (node (lf 1543675913) (lf 9297870667660967264284) (lf 1543675913) (lf 1543675913)) (node (lf 94905178124558540946620442) (lf 7896026213243641315372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892515) (lf 738675560167014408) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 1044909887320358920) (lf 3227913) (lf 3227913))) (node (node (lf 8412526037914533249156) (lf 112160655638556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559293) (lf 900815588623450158) (lf 17248559293) (lf 17248559293)) (node (lf 16040960235) (lf 1062934733740933134) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 972885281584218132) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 1071939182068629526) (lf 155659)) (node (lf 6715398561535624495238) (lf 9372080982320913285148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646727) (lf 8855446057362144362542) (lf 1646727) (lf 1646727)) (node (lf 132507057873069) (lf 138003206012948) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490266249) (lf 89620667334684) (lf 130849266335792) (lf 13490266249)) (node (lf 1062952877763674252) (lf 8855337962174994251806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716473473078755400) (lf 1080963973643927606) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663525096) (lf 1130538757541249062) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 7527172394363048755240) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338135) (lf 9298167931624653324364) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902398014) (lf 17181638811) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551816850382935736334) (lf 6641611578635998052380) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 963864884029325356) (lf 4362575901) (lf 4362575901)) (node (lf 16443613413) (lf 1098963530357309448) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 1153003977374351372) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3309929) (lf 972868789983297572) (lf 872488965)) (node (lf 26940786647049) (lf 7084324430306089467934) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564270217) (lf 864790090139303988) (lf 14564270217) (lf 14564270217)) (node (lf 8855504637150434525356) (lf 137998776270870) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217805837) (lf 10940039198) (lf 140753461166128) (lf 42334217805837)) (node (lf 96218744414351) (lf 9298122870339612098590) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531287650685304852) (lf 139650191573046) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139104664461493) (lf 135250333057072) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810733704834072708) (lf 112155823800387) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 123156577386536) (lf 135801968418967) (lf 135801968418967)) (node (lf 193520556818512) (lf 1144046255204073556) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358904033) (lf 1108015258960576620) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 123158188507292) (lf 7896017197248293535772) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091053) (lf 9372080991117006307372) (lf 16980091053) (lf 16980091053)) (node (lf 1908967) (lf 85221547048972) (lf 1908967) (lf 1908967)) (node (lf 3375405) (lf 1153003977508569102) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3211639) (lf 1062939679261327396) (lf 13221601413)) (node (lf 1044928033423917192) (lf 8264925058224903012382) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388921869) (lf 963869282075836468) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 90165322481691) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 130856380121168) (lf 95118293049477)) (node (lf 35737416605737) (lf 7895981175048344272936) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622509769) (lf 9298122889031309770816) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323415) (lf 1098986071620747332) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532435) (lf 6198817663272125448220) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362510377) (lf 7084360466799689891884) (lf 4362510377) (lf 4362510377)) (node (lf 876647) (lf 138553498501216) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 738665108900970504) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 7896071240443822080028) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114341567) (lf 8855256906177794457646) (lf 17114341567) (lf 17114341567)) (node (lf 132506789404841) (lf 747682759824424974) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 9076861011850404134926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3408255) (lf 972885282792177702) (lf 1122439)) (node (lf 59926672416781) (lf 7084369466302363254814) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 9372026952319524274228) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946225) (lf 137999849750566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745222791) (lf 819750800632234030) (lf 140753327816812) (lf 11745222791)) (node (lf 12282388627) (lf 810740297540993064) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 123158724870216) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 138004682096720) (lf 2072701) (lf 2072701))) (node (node (lf 153933104447496) (lf 6715371533333206204444) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548443) (lf 9297978762848117375020) (lf 1548443) (lf 1548443)) (node (lf 1089999768121016482) (lf 85221278351368) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3195149) (lf 118756383260680) (lf 3195149) (lf 3195149))) (node (node (lf 30239724199943) (lf 1080949679992766492) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 9298059828740921819182) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 1107970730014720014) (lf 16040943787) (lf 16040943787)) (node (lf 3211601) (lf 1044953870738718740) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 118757322784790) (lf 1106053)) (node (lf 1384489) (lf 6715371534432717832222) (lf 1384489) (lf 1384489)) (node (lf 1761415) (lf 131953073193006) (lf 1761415) (lf 1761415)) (node (lf 139104396091621) (lf 1130533258775068692) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 1080949679992627228) (lf 129756868476976) (lf 9597722763)) (node (lf 26941189349391) (lf 8265060166213724373022) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396716473473078755400) (lf 8265105215404137693238) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 138001863180336) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 1135007169977540662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 8265060171711282511912) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054815) (lf 138552156323916) (lf 6376054815) (lf 6376054815)) (node (lf 141304358953183) (lf 1130533264412213352) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10671546511) (lf 7527055294175667142684) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 8855401020266358947884) (lf 8389107765) (lf 8389107765)) (node (lf 16443547813) (lf 140747891343368) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 1153011673955860492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 90165322580004) (lf 1409392645)) (node (lf 57727112224777) (lf 8264916051025648255006) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 105565196386356) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1062934734277804054) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121271134789642) (lf 774711505823563816) (lf 140750642348100) (lf 9887797121271134789642)) (node (lf 131403384938639) (lf 9298167906335885885470) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 918839882737614912) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 134706416615604) (lf 107757508788251) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733704834072708) (lf 139646433132579) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 138549740404776) (lf 135801968320663) (lf 135801968320663)) (node (lf 23623114832) (lf 8855446079352376918102) (lf 23623114832) (lf 23623114832)) (node (lf 141304224555201) (lf 140754334679156) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 9297969746852769595420) (lf 417827) (lf 417827)) (node (lf 4362592303) (lf 7896017207143898185774) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 1044920335097200652) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 972868788506902542) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 140748494864420) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 9371729702649489375262) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1144013269855010868) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194287) (lf 118758262923300) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046286980775231620) (lf 819749693805658147) (lf 1062977062656868432) (lf 7527046286980775231620)) (node (lf 11215908654132681343016) (lf 6641611585233067819048) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123159866687688) (lf 9298239982621621616704) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280365782) (lf 140750642249755) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782210711) (lf 6715326497336932417564) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405158271735988264) (lf 7896017206044386557996) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 942115) (lf 139654083887216) (lf 942115) (lf 942115)) (node (lf 3449251) (lf 1153011673687425032) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 9371810766343270563868) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 7527136368864564609070) (lf 12819226783) (lf 12819226783)) (node (lf 132506789159081) (lf 882790748645785614) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 1153003977911222292) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 756694358065217564) (lf 1044953871946678310) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 9297978755151535980574) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097415308) (lf 864791189650931766) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695761) (lf 137999850012710) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1433743) (lf 918829992434565166) (lf 9076861061328427384936) (lf 1433743)) (node (lf 3557187621) (lf 9371756729744811786280) (lf 3557187621) (lf 3557187621)) (node (lf 2056403) (lf 138551887888456) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 138005219033168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1286299) (lf 8264898035527627112476) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 8855301941074556616748) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 1130511267736879112) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 1062968268442927112) (lf 3244303) (lf 3244303))) (node (node (lf 88859811084653856798556166) (lf 8855401011470265925660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 9298077843139431333934) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478765) (lf 738675560972320788) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391829) (lf 9003056024455457079316) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1153049058022850582) (lf 1138823)) (node (lf 57727112241189) (lf 8264898036627138740254) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 7084369478396991160372) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091565) (lf 747682760361295894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 1144000075715338268) (lf 1062977062656868400) (lf 13624270987)) (node (lf 61026184060943) (lf 963857187447930910) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309215443) (lf 9371909859828724056118) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 16846094384) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329093) (lf 12885426211) (lf 1946329093) (lf 1946329093)) (node (lf 3691405335) (lf 963862685006069800) (lf 3691405335) (lf 3691405335)) (node (lf 17114603743) (lf 14362001492) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 1130538761970434152) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140077751713934) (lf 8855220867485170778140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 8855446056262632734764) (lf 12953559221) (lf 12953559221)) (node (lf 7449944167) (lf 698140415009931276) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 972885281047347212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1071946878650023972) (lf 4630683653)) (node (lf 7046766601) (lf 9371720695450234617886) (lf 7046766601) (lf 7046766601)) (node (lf 1679563) (lf 7896107282434980642868) (lf 1679563) (lf 1679563)) (node (lf 69826438291503) (lf 1130538756467507222) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13758472331) (lf 900812295390167080) (lf 1098997069488488516) (lf 13758472331)) (node (lf 1071961176664260750) (lf 138549069316126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577667287) (lf 9371864829330008408128) (lf 16577667287) (lf 16577667287)) (node (lf 69826975260727) (lf 118760410406980) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2080563207) (lf 15033172003) (lf 2080563207) (lf 2080563207)) (node (lf 1107986125593821334) (lf 6715398563727063498796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305049) (lf 9298239994716249522262) (lf 15101305049) (lf 15101305049)) (node (lf 1157564759124213952) (lf 1152999579059339272) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1466531) (lf 7527091322972686172188) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 9297969756748374245422) (lf 4228309023) (lf 4228309023)) (node (lf 1908841) (lf 1130534357749841932) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 140747018207246) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 1153049058962374692) (lf 2617319431)) (node (lf 11745452171) (lf 7527082316872943042590) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 9298122882434240004148) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 1062939682415673380) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448981879698046982) (lf 94568939421740) (lf 1108015258624950352) (lf 9961448981879698046982)) (node (lf 1466419) (lf 7527055300772736909352) (lf 1466419) (lf 1466419)) (node (lf 680011) (lf 9372081002112122585152) (lf 680011) (lf 680011)) (node (lf 1144050110474928310) (lf 14496784464) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963870386419851410) (lf 7895918118056491204636) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1007677) (lf 9297969755648862617644) (lf 1007677) (lf 1007677)) (node (lf 1990885) (lf 1130480481410842632) (lf 1990885) (lf 1990885)) (node (lf 3358983) (lf 8560036922513145774088) (lf 3358983) (lf 3358983))) (node (node (lf 125905692565637) (lf 109961632350236) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 105564793733166) (lf 1581121) (lf 1581121)) (node (lf 1049465172316979368) (lf 118757658837006) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3547567) (lf 118757188304916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020807) (lf 783715955829489692) (lf 9076861025044543668262) (lf 4899020807)) (node (lf 95119232770189) (lf 864777995511398430) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958111) (lf 105565330604086) (lf 1958111) (lf 1958111)) (node (lf 13577312605488510795824) (lf 1130531060959739942) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722761) (lf 864790095440904244) (lf 9076897092324469669996) (lf 9597722761)) (node (lf 7852171301) (lf 9297978760649094119464) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956932425629850) (lf 13690896460) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527069) (lf 138004280311912) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 6420241642551826022428) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 7896107278036934131756) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 118757658787848) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 140751984984072) (lf 3375389) (lf 3375389))) (node (node (lf 96218610196615) (lf 8855446047466539712540) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 11677630510) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792429645) (lf 85222083657748) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408215) (lf 738672805482364950) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p37382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49f61d08288a4f716b42ed51d183ee0b6c3d1d1d10f4549e619081f8a4db013c9365277887e12128f4c1b323d149d62f28608a41f16bc216920ea4e7162c0278429080d49c62b3802aa4df161c027842924db11ac202526b88d2119427f525f8b16497a934c52109fd464629c84d6866716b42169190865b0cb41998386903b1f4c42a47e590b620742ac42138376084a3a8c7510fc9499e363884724cb216442652638b5e10a42c585dea4a7162c9295255a4aa4132930c1b300be47a62d491e8a4bf10a42ec525da47618aa92dc6970df21ac292ad255209549663c0878ca3bb09841c347e1a3ba1f8292bc1b30b520ca40fc52558b5e10b420d924589824912929c0530866101a928c29903ed493e0c3804b236548ce91987aca49b005c0108130a497415c924c54309b1491e03c924582d64002921c5690ccd49060c38130a47f0a6c0fb523d8c5a48ee2b486b0a39310ac8e452398d2e16542b7523789b2102c26952358212042c7ed8189026148c62ca91ca8ed3168434986c70966412c03d85bd083610742139231085e411c4178f511016017401a8769010548ce3e988310b8548c620e84270b8e15dc823522f806600bc7c9522d90161da2915c06b012148a62dc834180de106a19fc33f06e60d02913c5890bbd46d60d891b4a44b01bc2da84bd0835488e35882ed0c69488637c862b087e11bc28084d8a43f011c90ec06f0121486e07a815ea43306cc191822903f2474c2e4521781be48563d3921390a21dda908c565241f130420d520d8036005c0ad431b802e057218bc31b06d60c5a905c1750dca14441e3870f221e064a8a4c07b2291482629386530e3d45761ec915ca40f481c61c839b169d481e1c8838b071a2d7a0b1c4e909c60f54391415f82c600840af434f869e1ad20f0c1b9009a078235cc3b90a26469a35ac355186d18d635c855f0d6918c631a855d0c614816280847690cb21943d9c8450f65480e12b82aca4030f4419c51ff8ada00aa8fec10d02b947ee2ad855d0ccd446615686e5223147e63e98830a3ef164489e41c9836200e413881c8a3eb043409a46df8dd21b9c39f46db8db6159436f508ba11a423c335908a90bf0d9c42f885ca3e706ec10ac5bb042947c61e59160a3df140420451ed8b3210228f5c1bd04b600aa8f4c32303f1479e011856e909320fc42451e585d20e1a8f1c053026147860dd85b70add477e3ee87628f33020c3cc91dd90b61d928edc82b23b321443df51d78b8a47560fb91d38fba209a3f9c80b0fe5474642c87baa39f21643b151cd84b20ae270dc2fd1c35215e25588630ff3215c3fc51cb886a472602484068d3b15bc375869d09fd471e21985d8a38b16ac2ed485f90da1f2a3aac85f0eaa470e407853287ef0fac1fb51c189d613f423751bf86462be28dec1b103911bc637186f0a36f1bac8db51bb87d615dc20f83f6a3731dc43cd51b78d3213fa8dac2fd0af200f40e551b3821a04c28d8c52b07b61c928d3d1a70a6546be37485230da61c8a8d6c175077e05040c95189876e46228d5c39b0c061bd28d4c535234f0f8c40a88170fb546962f38138a3470f3c39244b7896e1d5c3c747078a0a1c1a09cc6e70e0a1c1c34b858f0add04ce099801b0271468602984028e9700543a58748a33f14d4388919d90d620323bec8570ef9466e1ec8726a333162c20051978b1a090c2ee51958ce6167c2e451938af20722390c3d50e41464625f841aa31f16242ed518d85e20e1a8c5c2e9067546261c883e2a30f014c09a480182ee2002393c6e90e4d1f2641f87c8a30b06e402a802a9bdb164423384009097164423384089077216441d47518ea2212a6f5cded1bd613fa8c1d17d105146062cc8055080945fe40587e4a2fb216c3cc517b821e0e1a3d0c30f02691d4e3a987a0a2f305f4050480189fe0dc40c5478b90021e2a8bbc50122eb10fc237517383a200aa8b2d1650f1545c631b82be8ec31e2c3b0880d0a6945be37482150b6e16ec393516d837608528b5c11302b545a6086815aa2cf03f415f516590da20328b1c5690d65458612c82bea2bf451429a515d8dd2149c3328724a2b706ec2de8214a2b31f8c3b8c8510ee1455e3968d16906b214441a51558d2e1ac28a9c50108dd4546396862916e9453e28183ab229b1b9c383514b90b61f828a4c5bd04251ff643687fca28f1e0440747b190c21ec28a2d115101d2006436885c8eaf1d5c40051438fca202c3cf5141874244c2390c6e90e41000600680010aee0fdc2e3913f8fc2216c414513d8bce18b289dc259057544e62d685d88bc7156c36c45e18bc2156c2f151378eb6219a421c0a30be644c23acc759108544961cc9124a26b21ac42e42c386860dec1615133837a06fc1c3513184b20a3a897c44309fd44b637383af0c521c22379c6e30de544ae3eb878190c21e02894c1cf074e0a22893c49b096d44962fd86f4a2470ba4890c259074e0e1a88fc1730305447688a87d69037165420347dd90b21e8a3aec75d0fb91d1e3a3881b0ab1446688c8710a2370ab488cc8710f7321143dc47b590da1ed288bc10d00554456430885ea2271f54888c86d0f15443e4398793902e1e4a435c86d10d54436051828ea2170e9c145510987c6441e435886d0fa91d6e3ad8786a20b05cc1c78182a20705d428983b9032544062f8838109fd) (ReplayFast.packedGroup 6 0x4ada422c05523d920fe0dd916e90471bb4880482180b64a9240fc3231259205e3379274902b017c928434f87be0d3a405c1b12325202637191aa900f162c8e3418f82ea063a0cac17503291bde37186f6839b06c40e641c78362071a0e5c1b1039506160b98184830305cc0c043f587d60fd21fdc3eb07f5064e0ba8192832305d40c841fb836607ea0f9c1b303e507de0d981f683eb06cc0fa47138dca1c4a387c6e50e1d1c36372870c8fbf1b8c89246f58dc61bd2388c6e50e211e563ef87948f131f7c3c447d3902e20523b5c7d30ed51d3e405874e8fd721143f547c590c21f123e0c8610f811fa643087e88f9b21b43e6406790da019a3a6c83f0e99201641f88528fe321443f842e790b60b9a3b7c85b0edd1d7e42c875e8e8b21643a24559904615623e8c8210ab11f3e40f855889c3202427047cd900a13823e2c80709c10d9e3e883668f871f3c1b347c18f9a0d9a173c7c305cd1d7e3e082e68e9b1f1417340678ebe019a00ac74d00291d163a280148e9f1d3c00a502d8df2163c91e500180f248420e4c57f03913f6e37492088e0f1b9c3834fb3846a46d27c9c6e9234539462d89196822f05ec08b46a18dd61a82132c1bd04c91c7e374871e8e471ba439147258dd21c92108c1bb0421062e0bb818a83d306e40f441e78372079a0f1c1b903c507960dc81e4841f06ec10745f18dda17c2382c6e70e091c0e37387028e031b9c380419f82f2067a384c6e70e1121361ce86f29063149c94f47c78b724a623d6c3d5235d1de637491b08ed301ec8ad45578a0a44b21abc37b06ea0cea050c31d06ad00160cb80a10aae065c00285bd00d61da420d47498d261aaa050c1970142155e217904a814340b40cb800500d602842df87792452106c82a85b520a2412c94185571f661d2400d924a81d303a40154779800a1da6260904a8e93092c0484557814208a42d1806323d21eb43e988310b8619cc81b42938a9219020fcc5a303664ad40fc40b186120e1a002c197014240043a4806d02d23f6c82580452506394494281050206085c7c98fb3206e024c03085bd0aa6106c82a84b30b420c94002904707d600ec058876920a60a4c2ab85c30cd219e4339904f20ae41442f3858f244102c60cb874900da40048258e51020a3e4c0b48fdb206e02840818fb300c2154c82a85a1000a411c01d832501264a1410b9283109e214c426885b107e21643b7882d0ef21f1c2e180e3059a0b1c1ab80b11cab0bd40bf81329ca3412c217819685271d242de819700da106c25d8521037640047288e55021248d4015844709fd0a36146836d0525475e2738484a247195c3444749a00240b481b92bb0e923eca3bbc66b0b811d260508225032e01942d181b30eed155e414882710b621643a4884d002a155c3634e53809210ac0484e4f8126038a419c6570d191efe11291d68aa710bc25f9228853b179c31541838b2249b2003c3d1224500160cb80490122085c94180a11ca6393c08c840708061644225904f0cf2170c414882b10b62144082810310661dbc3e187bf1f263ecc923809304de0a7414b80b705ba02d4304838f06a20d2c00380050aa6060c17387878f0e0d9c40b87d0a53b08ec94e523f845248fa923c0a10cf2065c92382d8a58304348d9802b0196141c95fc44308e54a0e0cb80a10ae215dc94151d5844a06cc8ca829b23a94af621f8472a577040c0cb51cf8b66473a8ebc1b3053619cc8eb52b9a3a6171295bc22923d24ad68e985c6a56704f407052b189824a9a957c4ab255b203c3fbc8610fed4aae8db84ff022a1292954c11109fd49e60d982a703ed0fe61f583f8832f065c81b525b8b7a106a922c1b303f148fe0d985a324f148be1d58386a39f1c5436b421580ee06ec19b82149ea3163c92d4ad781f200aa3b9c1b3247d065e8258f51248a473c7a880a1047a05ac0b690011fb601e408691fd02c206341e981971f66016c56b841b083a493c7c9922f0126020c3b980e095af3ecc050859d0b7216f42da833b205a414416082e9053219cc56b835123a14a9e03c841aa54b168c92852a38aee167c33985c4a39f02842df82528ee7473c3b951f98ed647e42e252a1a3f21daa94fc66523354a7633c85c4904b1eb42ac87d31049483e03c920ea537120427f529980f2132c20d40a18142412a94bc053080d24b6113805f0b5224b28cfc511233d4a5642d8832a52710fc27f5291848a0242947c58109521aaa946c0e3251721643b9483d90a220f293ac26f0afa117493a52898f460b62943c2a717a147460d991d0a50b011404848418c821eb43e98840a497065c0ae4777853207dc3d388510eee038c0499284a48f09bc94240a18142107492547cb90da1f2c1b340a1814201bc9238f50a4bf16bc92f5285820a3e4a941d1cb208d49460d9822324a14a0628e8544a4ab1a5c36b477b8fa61dea826c5870bce1a0431740a1a4aa3d44050904ca29306ec8a4527fa42a038a496d1e90d262076363881d0f5902862d7843108364a042659055125a02842ef858920a61a4c93f8090814310c42d7841b099641544958e51048a022481690370646321c0a88105020600ac7d984470532028412f8beca503412c800843106664a04048804502d23f6a940d00120aa0c94122833f190d49fe0168049008a411c7ed8581060212a41fc87510d55)) (q (ReplayFast.packedGroup 6 0x153c3348e5120c2004404a90fe81c7169c40a409585fe4cfa008c5890bb1003e85490fd1e5e3cac98d829f23063e0c946805b268a1d943b1883b0ece476494580e501c60044007809505ce19a432187dd22fa3eb428c83c70c721c3c91e886f20fe39448309273218a16140e582fb05ee1f02173d17d05b20b6c2a7838d07c21464387886f10e61ec43e0879304f60bdc0c981cb063e152c1734643885a43b22a7c6430a9e1912946d1831f0642a487e829f00b64c6c0178093251a4d168c18f830106437c21090c5245343b4929920f24514d0e22593418b0a0fda997c5a7005e4cba99fc58303954cf62c29196a67711042f8533985d20cf299bcffb230605b47c1533582da3fea999c04f20954ca69948ffaa663169c02f932f854e020c996d1df03ed4c9e21090dea6374c6c99390f6a65710b42ef5329a3063e0c0b3931da63a4082946d28d0ec54c9e8c18f83263a4c960b59020a64701dc980531fa30605ac7c1531ba30608fc7c1530f88521012982c5bd04211db63a2876d016948ae3f88490a45340840b48ffaa44b018c9145183a1da42a48c1907f0442489487b922b0b4e43f4907848320423f3c0328321053207cc3d3921301c60414982522ba4564c3a979c03904d646f2915d0ed245641842c1858525e548ae91290f72152460c83f822121da091c9159021067e0c8457e530fa44a43dc854918320fe088498f9021067e0c8498487a522fa4c3c830824715f94c3e91290f72152460c83f822121da4c6c862923124a643fc7fd8301261d4c6e8c1907f21520884020931b039646f47fd82f504d64a747d6531fa44a43dc98ed20f21d94c6e01f82fd039548ae21c8047048e48aa987c03d03954c26032832124894896854918320fe088487685a326064c242e188270fba45449128fcf00ca120c81090fd09820a6c0fa831d24354c2687685770aea4bce862923121fd48962d1915103ee3f3c14d92f2a30743b4217931f048241848c190ed05fe43fc91890c521524c3c87b823b2606437c20f85cb1052452c82a9308a3074c3c87b931f04824184854823b230601b48768f311e5a4c7486292251ff6461c09991a10222496c283843f097a13fa912d0ed263e090483090a9261e43dc11d931d218a4c6c2bc81b100da3cc4796803d1f661e5c8be882921be19f42e185510b3e43f491291250906100c25d84c11f9e11e4810806109fe042c3a2846926094c7e8c1806d250a3fec98f830105fa43fc83080472643165c0f3531f80da42a498790f70476024498dc049008e431498e9060a61f460c03690ed21523cc47968439048a4c3c2d8928520c2489c7fd822d21fe0c0c57a5183a1da460c98d90f7087209142d89226a63743b48c19231218a0bd4854823b263a4c6c830531d8aee42a402081cb22fa4c0c41485cb083e437a8c1c2f500da43b485490ff263a418418b822d0b064c7c12290f7264216f4981925b097612f426090df26464314020841f0396460c2e5532380da0c5c02290ff20c2160c17a90a91e623cb48d0843f09fe11a42838fad026200e4135810f03960c4c3cd836923b20cf416c829522d94c8621790eca63f43b42179284a63b43b498dc241008e01b421785bd229248ac108931985d20f4419e51db85b2476c2e5531789c6133298ac3a722614c4e0668470a62301b4048530f848e011c0369300a61b16340f2530ba2fa20a42e25309820a3eb2983c7e70ea6072a982c0931f5948662d59218a60719f486f53018b62163497fc2130422079c00381e4a5fb16640f352fb86ea0a3a97cc59903c94bde2909276a5eb494c86252f3890643f28b7c5a322dd11de2d1822b03ed11c623884e708ed4bc62de80f704210ade15b85b722d903a608680e923f924b615b892ca327464c82a52ef87a60cf2976c4a30d3e045a975c2f502654ba60c681aea5cf0a0c972c5eb01314b8e1e483e8a5ab14cc3e2880e8a93152496a52e18b224b7e2358408a5bb19f4338903ea5b70ba418852d98b76084296bc2610add039e27684f509090396073800b01c94b5614f86408df71bec31a52d38ac618aa968c529033d4b3e2f7809981320992966d05508b24aea8acc57d012600ec13780b522b20fda965c52d035d4b262d585870d02176a963c5870bb54b1629684d2a587115c8dd52bba38e124295bc43f08d94ad61ea8386a54b140c380529f8f02441291fc065247d45be8a8867d22dd4a760c38132a533140423652838aea171a82ac03b20a949fe34b91cea4eb19a4248526d8b020fe2928c529248f0f4c0cf523d853207da00ac01501c548d6024858b080948a604990478532411a910d27f03e5486634285d8a42b16b492a5211837600aa904c2ef022d47b62548ce0a3ab151c1fb4015a42600528e3c7f10fc5172e2e585470b9146d62c892bca36301bc43651af8a56067a8d5c44322f10b0e1e882c2a3471d3c3d5519788b20fda8c9d13f225945be8e9912ca2b7111c242515180c60a642d181f6a25b15dc2e251258b6a106a880c063053207dc90a80e6a0af161c2ec505588b246ea829c34b184541462ba85caa09f1644202504b8b16101a05dc0bb0055411e071921503ed40de81b903b044240c281bc229047640aa496c5b7042121b62d7841a90c3168c90c485b8e5645423dfc5a30f7d21662b9929c90a7168c8ea48518b46) (q (ReplayFast.packedGroup 6 0x2bc0c253b78c1a18642b753b5837a06ec15c53b3829e055401553b18a221b940b987c489bf0c3c26f53af84be0afa9d6c6170c1615ba9d5c6ad0d5e15ba9d4c50f0a2233429d3c5650ab61ada9d2d1470a654e8e8a38534a743062c18f847081a303440c5539f89ea13bc266435b832a09f68b2853284ef09f41ad8276a73b14442898a8a879b0f341ed8740a737108420f8f80a18742dc7b6842521854e660fe82bca72f0ec43825395893612ba9b9c50926e54cde1b6836903fe4cda26fc59703d1113626f844d09590b0633282bd85820dd415e539381ee195c15f53918e5e4e1e32a9386a71f31041a28c86a71b07f49c5c35705754e262c681e8a70f0f6439253858942045a9c1c3a522994dbe3e3925b0675218e9b78862a70318ec9bfc3c70a321c429bec44722f149b608c926ca4871594921517181b245c29bdc5271f254de61b6836906d607f415d87150675078e0f193778b2e164c384537584ae0b1c13c5373876245329b8c65701ee12129b7c7f9095d4db622380ed22f14dae1049200a6d31b2c36893678c36183c2b7536587761c3a9b1c3970d521bca9b0c503075e147c39583d5229a1c8c3928613268948a61d79228a6b303149ac535f84b203dc33283d9057d4d760e78310a6b718ec3885359817a00aa9abc1cf04914d561748314a6a713bc23953518b22101a9a7c6bb02760cfa88ed11d0de948a62819228a69b19541ec82bb00e60afa9a2c5b302714cfe4358710a66f03bc15c47fb8f121fea914c73324514cd61ce85f30de94c9e0e792eb264b1be414552eb839e0c4a946c4150add49b63518314a45f01cc01552298c3e45328d8c7d30a5d460e07b91f0a2d301e48b448658bf61f7c4328274a22f0f1c38790ffa21e065287bc6c51a7943b6090911ea1bf0dec14544dd86ea0a2a230c4dd08c10be6362870e84f70be413d50c58b2e078a854c28904ba18aa83fc053209d418609d86bb067940860fe82b89ff716149794fcf808e07927d6c431236102ce2c480b29f0710b48664f2f80e2445a795c6b70d620ba49174e558f324bca496c54703ed1f0e94d8386856f01cc15b4137875a04da3d7c0330f324c6a3d0c5a300be11dc92282e1077a0ab43dc87c28c8b168c2bc867d0b8902ce2d586850bb5003e0078483016518e6254926c854b01cc49640b39caa191431c91831f063f3c02d82a5218a00d404187650ede4cdc0bf81871f5a024c059845921bd191631c91831f063f3c02d82a5218a00d4041876522fa4cdc322805120c2161497581ca8c8b460c7c1933702d646cc8104639854a43148c193271f050a9699b864520fe460c7c18fcf00b63cac79787a11caa43b492990f71ff641840198639054315e401985a300b61d943b1917d0fba202c0e5882108ee4914170839305420a943e587af04f13fee99b8053267d3956322907f2306089c7c147a1a45243dc99b80530f42206c87f85750c8a41fc8c18f8304563f3c049802f00b6101c20185990896418472a87650c7318e40414e55a3063e0c017876f22fa02cc72a81ca8f43191483f91831f0648a487b85a31f9e08ac20e85c90ec61f7402d9245245a20bc322907f0b46460c7c1822b266e014c19090210b8e04342bc857520c21e8487f4f31809a0792322d1831f064c948c18f83215208e479890610066191487b8fcf00b64d143b2917d02da43b47fd9253218a493c2c292f31f593cc68c18f830c8a43dc7988f2d04864a34991805126694d1e108800704254c0e0288597061e079a322c64523063e0c7e7805b215208f49a390c5006a4c0a9a5c67d0b954d1e8c18f831f9e42a402d9346a693013c20153478c8a460c7c1823d268e4c0e041922d105e4c0c2e55347a3063e0c016803320c24cfe2cc90ed2653109c203531f884e100a98ec59508114c6e2bc92f2a61f195c108530ba3b20b6240ac57910294c061328386a53717bc132528da63e408287ec5690aba1ada3b9c5790b3e19cc98592f28b9300bc2a4c05b0105003e2e4928d20421dcc2a48fad21fa003c87b859f2636460c7c1929b00b2017c83f90df0ce2464c86290ed25eb1304213925aa5371dcc8c18f830a923eb4017931b01054a363b991831f0615247d6802f2636017404185c98ee643f400790f70b3e4c6c916882f21be19c42e452738b32015420351f9905e39469168082902b47e40414773801e43dc322d1830c723e0a321c4bd097613fa2a4c00f21ee460c7c185490c73109486f454f88960fda2a4c54f2636460c7c181011f9e016c04181011f9e43f400790f70b3e4c6c3b1922d107620bc85486730a9217122a7d0df001e43dc01691831f0600cc8308035218a00c47fd854f21fe15d487e859f263619c42e2882b0fe212442259181084e43b22a7c599061e102406681e88a970bf40e3431f80a6206a007d1831f06003c02e931c801f003c994409584d60b62007d0df23063e0c18f8095001d0c7e8c18f8308424bd4876400fa15243f486f86752636460c7c180830eca1d9c8a587f1063e003c7d6431f863e01440299061267a431218fc31f09210f861219300863f112c22c90c505f7162c98742e788f64a6a071c5a70ee5003e0808fcf23063e0c0078095806a00c48628ffb24a643b2007d1831f0642a487e829f00b64c6c9a287650ec645f43ee883b01c641fc2d88643001e) (ReplayFast.packedGroup 6 0x369c75288dd08ea09c49e58e4688eb182446e84752797011c0288d6f22b305b46ff447589d613f41f884750c12369c752845d0afa2374016836f07020a3c8ac8d6f1c8e11742be823303921e7c8bf83f7277f108474c51599c8e05dc4c3802d008a37fc0908177039a1e7c8bf915907f5182630488dd27be361c023836f07020a3c9e58ec71b764efc0228e151dd213ac27e847508b24f6a9efc60911ba4f2c763802d1b764f7c72f8051261d4f7e1178ffb0f3e45fc9ef933d1dd14f7e2108ee8a79701240298d87261f05b470a51598246261a6fbc093016918261b78381051e237430491591e4a4f2c27e84eb009211d46fb8049008a381413793d127b537de27584fd009211d4022804704de11749ee8df71c1219ec5c58089159608646fd85b7261d4f760bb8b87930e048c5c353db82ee261c022804706de0df418893daa79713f42758d5d0092011c23a93bf27a22e329e4d2bb07ed45668ac8608a78705b4706515980fa3c9624181069b8b0fdc5a1c7e1010528ce22e9158906f20dc8bf83f68c130e041bb8609107303dc15f4835a2fa1ef23d1c7a300aa01246b347a39aea011c725469180a605b46fb460991ba0dbc1c0828f1e4a4efc519866f107218246b38691106a1e8c72248359e4a20e430486911ace0dbc1c0828f11ba28cc33793bf106a2d0c1294dc18a260d6a5a1c16b1cae483c70e4835a7922b42348cd67042e4f3c11e82110b62396a304c8391e4a182410b93cf045e08c410885b11b0518262bf869110720dbc1c0828f11ba3c94519866f0bca4efc0e4879b106a182422d8d790d220dbc1c0828f11ba3c9451985e5277e19bc2bf81c90f3620d4304845b27a2237402988d582da3822348c83906de0e0414788dd1e4a28cc33793bf09d613cc27e84f9104600b46d08d5d0afe08bc8de87970fba2d0c3488da300be038a348c5e50cde36842bf802d045e46f48be88290f2e06c400e836f06fa4f0c6db85b122da23546d583eb1b8a1d1c348856f0b12174c6e0831305fe2d6a6e2c5a51b8a0ccc6d948d59b4206c400e836f06fa014c2c58d9d062215bc17e869111aa2cf43a385a50c7e37143658b60a787167c2e284231b5636cc02992f5261b36740b38d9e96870dbc1c0828f261a2b449e48da290730dbc1c0828f11ba3c9451993bf107236845a18217046208646db93bd1b452d0e2bf80490cde179401693c3237920e627584fd11ba012423a836f07020a3c7928a330cde17949df8839168615fc0e493c38f3620d49e8860896870124725845d01122b2a41cc0490cde085c41c8e4b08ba2d0c5c5829b2792391241cc217009208c410c883908ba3b0c9de8e70907308642bf8217008a19bc2f2802d02ee261c3048b8b10721d4c9e481cd024237ea519d3bf09fa13ac6de8e63279628cc6c5804908ea3b2c22e8acb046208649e14a33a79636f401684fd09d608bc0e4879b0ee228cc70c805308ea3b2c22e8aca946736f427e84eb14654f2e2bf8dbd042e07243cf917f279601240298d8b1bd705b470c4a3388e63bb422d84fd02f613cc27584f902f22d0c51980b501b637ac0b38f051c76130492553cb9b7a00b427e817709d611d4765845d130e0fdc1fd93cb1b1601140918e18a79710847764f2591ba0dbc1c0828f09fa05ec0bb84eb02fa4614023805108ea3c947658dbd1b16386422e826f130e4f2c0ea93db82422d4a9e5cacb044608f49e1ce851e324ef62d882109e4b13ac27e817d02f6461423a88dd008e00b41b78381051e3c949de866f04de4f0c22e857d102e2d0c5c58837053645fc1fb93c91ad6108473a53c9842216c434453c384de35d498693051ce14c3614d822315893c96028804702fa05ec8c2802d03aa4ef47928d7502da38123d1c29b0b4e017c16c87a303ed484625f833c9e4b09bc0bb845d0afa205c5a1898716a620dc14d917f07ee0fec0948dfb1ac6090c2118e1091bb4f64986836f07020a3c0bd837702fa4f0c9e588dd24220aea46ed3bf02f605f49e093c911ba3c9414d92111d0123769e088dd02f605f422d8eed0536484473a53c9a78205ec0be8dbd053648446d153bfa7924efc6dd53c984d609bc72f53c5a78a0a7c14c8e84a78b13f427984eb09f2373c14d8deaa7870dbc1c0828f09fa13ac75293c31b4d4c361b78381051e13f4275930d1d4a369c9ec93c388e6391c13888dd08b63a62986d3d906ee0dbc1c0828f278a120c15c93c302f605f49e4930d00554f5e73882991bad4f266d18d9b1b420a6413693c0a61b4f0c137836f07020a3c9e193c5261a22dc2b084fd09d611cc46e93c927a14c369e284fd09d64c3423993d6a7b305ec0be93d2a61b085c6d18219044a36849868db6a7af05ec0be826f11ba4f4422d91851cea086400253d5a3be020a9e9c1b9005523760bd817d11ba00aa9e8d3d108b6115c6d553d19b5e117475c53cfa79e08641178d6aa79f39141118d66a79b4f3411882251c894f3672d82191cf94f0e1b78381051e4f140bd817d1b763a0401581b90ac2397c1358219116e4f0c9e48ec6a79713f42758472a79313f427593c708e610129e3c42b085209329e1c36f07020a3c0dc8e5f1b7609ac27e84eb07e211d49e188dca78b05ec0be9210a787116477453c182f605f4467802aa77f09b46d053bd808e01446ae816d1b394eee0a18190a773)))) (q (q (ReplayFast.packedGroup 6 0x494c9078dfb02ce387a3b9cb811de216bc04a8f250016161c3d28f0524a6483c3b947a580be0dbc1c0817d02f64614144841d005e02340bb837702f218dc14d85a701c60aec3d287a722fa1fc4704867523a20f7c0d7852d0f5e124a704c17d02f646140bb800504d6071c4bf93c10242014c7044095883a023400584fd09d611bc70c8f3324ea017c14d80e30f4a1e9c8be91d920ae02542108ce10009025675c8e4b0cea025282bc17b02fa06e4015805120ae1a1c46a84211db1415e20e9056a4eb39d42108e709e673bb42108eca9c33002c2c3838102f60dbc0be85e70d0218bc2ee828903a24f4a5c0c08d1de2002c2c384fd070205ec1b784eb02fa2e042378e191e33179c340862f051206e401581d12591386601785af02f605f478c81b90056014498d805f01061d943b1876722961f743f880e31dda3b2c70c84590c723ccc782842d24ea004298dcf1902fa05ec0dc802b00a247fe6fd81671c3e483c73c4f19805e3c6473a8e711c8a3fec8b1d14326793c66017805f01061d943b1917d0fba038c7318ffb1d952e060468ef100160e040bd836f02fa461421482891e4a3c6402f8b809e3305f40bd91851e322e0673a8e851c8a19d41358b810d0e3a4278cc02f01061d8c3ee817d02f646140718e6304d609245644ef18d2202346db8d831dca39f47788f251e313bc602f8223005e05ec0be86750536038c3d387ab23b248b416c808304d6108472d91851d8539a60b68e109c7700bc01a8daa9c5b458c31640b5a37202d26efc033005e3682670c22f1ff5137e02884de925316ac2ec47af88961002348cf250d2205ec0be87af230a230e4618423084a3ae2461cd79083e35d23d7c691011a05dc0bc87af1aba362c6b3867304d608c498d879b1afe476416e83df035e150c6cb47af82f605f411e8423084a3ae476f8daf1dda0014339826b26361e6c8ec82d9053639d40dd92f5005638b402981671c111dce70c81671c751a4604688c3047a1a446d98daf0cfa4f1c6d08579006647fc916882f0b8a167c7928dbc8d233c9427e84eb02fa05ec348918508de023446187af0b7e1dcc33e89291d7e10ec22c8ce29253023446186910ee619f49f2477382fa05ec8c28edf1dda3ae43398ef08d230234461869127ce1dca348c08d11861ebc11e817b02fa395c002867d1e4a398c2cf91931c96109c494869100551ebe461808d27c616fc27e817b02ee13ac0be8e691dbe1dcc72b81b9230a00ac75f846f0876014422c8ce11c191dce11e87af0ee6016c78284831bbd39a604688c327c64f9c73487531c3b05ac70e4e698016023446193e31cd219a49f2c17b02fa06e48c2802b00a23bc47028ef58ea6059c7144ef1847a3bc4414914b27d241540b387531c593bc695192cd1dd939a633493e7005e08f40bd817d0bce1a0c2da93e50eca48b48a5882f1cd206e42c9918527d215bc76c9055225a18e42d08ef10d2e3bd29f4c17b02fa06e48c2802b00a2382482a8e04a7cb00bc2e4808300ba1d4c9f253e7847a1ebc3b9805b00ba1d4c71d93e5890637229f1c23d1b664f1c6d0803323fe48b4417866927c308f42e551ff810601748ff53c782f605f40dc802b00a236740b391ff8ea6367a8fcd1f92259230e7928d8b0b3e023433988c31aea35746bc823b23252766118931a91873574046800b070205ec1b7817d230a0a246b3826b04621dcc6c585e7118625c63418d96918716440bd817d0c5e35e433e8b8111c60ffc01546098bce478221cc5a10b8d023621c8ea10c12023411f8d6f008e230a046c4391d42182404689711ade109474c497180923a5420f8e988ea705ec0bc84c102b9023621c8ea10c124f7c0168da709fa05dc27591ff0092011c0228e951c8e37fc74c846f20aa11643f38753039604844b8808d13b147fe21c8ea10c1200b474e8da71ade47fc9e38082a7bf15dc2bc8e9500aa391a9edc1db05114f1e3b2917d22964f1c74a90551d314f1e02a80531c8e3ecc6ff51ff82f605e402f805d1cda388c97a84c102ca0cdc74a8e991d5e11642d08000918708d472346098c123a723f1c17b02fa47fa304c4391d42002c1c0817b06de05f401581b9037615842b582891c8e39b42d1821f0c12109c9a846099d32369c27e84eb1d2a11bc20f91930cd218ba23ad0550fc61fc422c841f092110e60bd817d087200ac0dc836f07020a242b581bb0872002c2c3860908ea175c31793c7238111d60dc836f07020a242b5858708ea18bc20391c08c1310e4938800b0b0e13f427986091ade10c42ee868110ef040c24246099b4e06e472381bb1cda0dbc1c08289087249c40058177043a22dc43b8609015e230c21491c0a4e305ec0be9270887310e410b800b0b5e161c23a85da99c327640918ce0a797158c31944399d3a16bc9ed8e95005a369c21c804500a235bc7238e9908424cf43f3920f0ed6388c02e8082887337fc21c8047279635ba21cd3db0016161c02b84390bb211d400553db8016161c74e84330b5e11d42ec4eb38b0e2bae34085d891bb0c8c57546098b0e177423ac6871d65002e46e860908ea3a5402a80491c8e35bc11988dd0c123a946d384751d2a3a7402a8e4704e201246b7802d03921e6c3cf8771245a4f6c7508e9908b6109405a800b01054f6e21984fd09d611cc8cc53cba41e059c71144758c12) (ReplayFast.packedGroup 6 0x38dc92981671c29051e02693d8805f002c0808dba8017051c6c3802f1bce028c005807110b5051e0178de701462e0206fc5a70ce2107c10f9192805f028c0178d8700de002a017c0a3005e01ec046402f9d02089c051802f09fa13ac239841d084a108478a91991d8d00be049805b1d02051c71b802f0b921d8c06f82991d49051e740802f00b6051c6cd85c90eca1d8c8a58d9d0fba491418e8d5c9b3b151c2d185a91e2a3cb43e38429232e3b1a6cdc4251e2a483c7804d5d82f605e403c815a828f089c74040df83664a2c3ee81f703e6037c2a881470e89205610e84250b462052670c51903292e06034800a95a3471c1fb4ac580a24f62518c573045617124ecc8c323f23ae2494ce991dda038c73a48e3873a1bd243fc07b2609216e0b58e368f7b02343de80f11ac120ee14d928901c51ef66b7808d00f601e41bb80d907020ae46b582990f7a35946b5837706fa0ce4110832115b11ef610b8d6f011a01ec6b580791aba024c02c82991aca0c8491047bb88a61f32202c5870bb90b662d19224812b018c823408d812a002c20282d90f7a023477282452591023604a8405037605ec0be883b0f7a02342028929012a06ec6d18eb909fa13ac237838106de0a2442d800504621eec565808b15920fcc56647bd812a10140dd817b02fa238c0468a310cfa002c20280950376368c16c85b7259208444ec838102f60dbc0be802b008e0a2456292cd008e1ef443f808b15912b1633e841f0cae1ef443f8ad09463002c20284fd09d602540dd8da308de0b64964808d13b20e040bd836f02fa3b0c22c802b008e01141448e5b1c2209ac9ee49d985b2002c49489d9259236da4ecc08d080a24a404a81bb02f605f441d81bb1b4636ac20f817b02fa00ac6d08231008a36746d0836f06fa0c4417e808b15d924a604a892908090b6604a840505b224a60dd817b02fa238e044802a91b72764467d30b0f350b66202838106ee0b6243fcec30462392a42dcdaf04d600123decb811b551016518836f070224a414487bd012a023400583770572338443f93c5119e4f3447b803904d6238c4ec879b0f3e1dc48bf840520aa4f5a202c59100921eec0478405089637dc02492711b46164421588db10b61a0c6f948e39bc60a6473e485b8bce18b433388e30cfa0b34246885b1e4123de72282991b99233e2c38d9b209921fe670837707020ae41b78929051202540bb8ac50ac2233c43f80af11ee366e8e491c0958b1ef40468ce106ee0e0415c836f12520a2404a800b09fa05ec275817d1b4611bc6cd802b1b3e4f34562826b1c96107c72d4ac581122b126cfc4fd09e6367a6d1c17b02fa01240154d9b811a0ddc1c082b906de24a41448095001613f40bd84f309d605f4237802b1b364f346cfd04d0909366e045808915b933861c0836f12520a243de8095011a002c27e817b09e613ac0be8da31b36368410c84851b3e00ac024846f1b563384826916f1b6d367e00584f309fa02543de837707020ae44948da1011a368c10c8d9b053212141b782890ac222e404788f52392338627e84eb08de36ac826841f1b6d2e061358e4a925302540bd817d125128c608180948f7b02540bd817d0f7a24a60dc883b808e00aa3dece751b5e0254046838106de0ddc144800504d6086408182b91bb60a64562808927811eee0bd817d116e00aa3d7c2ff158d1e9607b81068d2309242ee42938b0e1a0449440958d2202541498d830f4a05f40bd81bb0056014c70881671c664bd477e47a5811a1a441498d83012a3b0c0be817b037600ac0168db71dca1e9472d80511cd11e96210916319c10a4e04a800b07020dbc2c382930bce1a049648243051218bc92f91c085b34c1497882be8527002c2c380950b7a0a4c20e82d90d0e176216cc2d90526365c76c84211df11e8e75f84211dbd0a4e00587a3085a0a4c3438f0e85271e8c2168db30f4610b476f82930f4610b427e84eb05b211bc04a8ebf011a0e041b784591e0a08e433a8b1904860a2472b826b17150a4e27e84eb05b211bc005808d1aba35e46c58d750cea11641498d128f4713f427582d908de023400587a31aba35e46c58d750cea11641498ce28f4713cc27e8485012a1e8c12192f08f47023427e809524b613ac16c846f07020dbc14487a3241e36cc72b826b16fa3afc22c8ede8f4713cc27e84850f461e940b58d9e8f4b09ac70e47a381b205e41bb837d146203dc3b4833d0da61aec5c28519222d1dce2de877301ee45b216cc08d001602541b7838102fa05ec8c2828905b213cc27e848502fa05ec0dd802b00a603dc3b493c30ee70ddc1be8333241e0cf216cc17d02f606ec0158053230a0fc46ae8d791b161e8c33a826b1ac60dbc1be831105fa2d6c149c6871b2d0256046838102f60ddc0be8ef1012a35746bc8d6b0ee63c9415d8d8b0536169c33a87a5230a359c01c826b05b21ef43dd917d10760a4c8de47a59ad635e46ae84fd06ee13ac1be846f1aea11646bf8333241e364c1a18d6506522f1a3b9c0951ad608840464095811a08e40468ef10016161c27e838102f60dbc275817d012a368c02f87730f4a11bc71d80830ec61f740718f191b791e963b980951b46017c046817b02fa46147928ddf1b7a020c8ef80e28ee702546d78ef1084236ac6d99253241e4c3204acef10b5e2e0404a87731cf2)) (q (ReplayFast.packedGroup 6 0x452c3ee83f70b02151c3b981f71d21202e0b58e288b0300d41fb85470b0207dc74447e78b5e161c340840f0bb11e8e3f387a31d7224a401a93d48fcf05dc0be8e631d9600cc3cc808304ce1d9406b914b26851e8e0bb817d0cea1e8c13380d708961eac071922b0f4d1eae7228e7100662d0c9a047a3907639143cc8e7086670fdc8a191bc85271e8c20e833300ea374c1508d5d1cda017c0b88da100160a4c7548db7054e1e9c90987ab1c9e369a3d5d26f277e3a523d1c33300ea374c1508d5d1cda017c0b88da100163a7421682931d524cbc6db8da70f5637cc7284333854235740b8800b02f605f4046802b24de3a549df83331d391e862258e14866739b41bb837d0666483c2168eaf0686388c19489108543005c046804b054245622a7c101011911de07b82b88543005c0468171001613f427985af0a9e0a842168eb308ed0a862d7804b009e005c150804f0f46017c026802d1b42002c04187650ec6452c3ee80e30f420fdc72b8f0508961e64133904c8f4301346d0800b0a8e16140fb8e63052a00742c3836f09d6179c340856f0cce36ec31580d30c59153e0b6854e8ee71a1c816454f82e2005c046854f0016012c70685af002e13f4279842d1d661dcc242454f82e2005c046804b23fd11de08084848543381477a8ebe82e301f40058dab02e210740c188c302e236ac005841d03063b0c2108ee482e305c42a78e7d00be36ac75082a11d8600d46d0800b02ee05f43d0801700ea11dc6f180831cb61d943b1828722961f7406b923d089647523d0c1711b5605ec0be87a11cb606e4026802a8f4336ac2a781711cfa368402f82a11d8600d4041876522fa452c2c2847707f2072c02581251c21153e0b88dab1aba012c734447785423b0c2c280351b4205dc0be80830f321d94133914b0a9e035a150c00b032f164402792de82e336ac03e800b02ee05f40b882a1005a00d40198e0901ae0a1c0cb42a182e236ac1508477102a35740278eb888ef36ac1508da108ee3574027804b009a3a5476586730f4111de0b882a10fce36840bd817d08ee46140028eed1d3239d42bc875288ef11dc74a47e79b42016403d80751d32202c73a42a1854205c43f388159cea017c74c8da10906202e6ed93d510411f9e15083f102e2368423b8e988ea7017c3df447780fa3bb42cf86731cea017c4ec42a19b56357402588d502e336ac6d08dbd1bce013c025804d02e20a8433e847709061e843a992a31bd51d4e00b882f245a020c02e816d1bea1d4c70647a19c9638142bc8ecb0b3e1714322c82922fa3eca23bc67d009e01340258da1001619147258e051bae15e402d80830eca48b48be882f0396171418185a10b3e3b3c76984771d95191633e804d0096368432281790fce452c3b58829010644b402d805d0b4237246f783372419191633e8da10c8a20a42e546458aee0fe46d0917d0c8a20bc916808300b6373470e8dc68c8b36842e544778bce1a5c2c791e0854336ac6de8de7009e01340258da11c8e3a549ef8dff0202374c02d80830eca452c8be8e1d07f105c66f380171b7a36840b8808300be017470f87531cf105c66d58de7009a012c027801d1b7a028c6d0922d105e3864150805f02e10a86916882f0eca452c6d0800b1cda39c46d78dfb0cfa179c2da8639225a3a242d0858f1d1a1a5c2b741718af236843b2917d0396202c1c9922d105e1d8c3ee81710c8a205423b8d5b0ce2095c15087a09c33392c7238e450aee19f42d185c49bcf36f46d58da1001605ec0be8d5d1c66112c2358e371c76020c3b2876322961f7470c91bb1c9639c40dc8821005601d46f34e3b82f605f402c805f005606e47224e379b5636f47198d5d1b4238dc005846b089636843b2922d229620bc70c91bb0c8a39c2719cd5d1b7a36ac6d0817702fa035c1338e3310161e7c9168e378106017c02d81011b9d38ce005817d02ee035c14382671aba36847238e450cfa017c2d1883b0106398c3b1922d0fba20bc410912d1c6536f66d5807d001600b401a80331aba4b846de4e338906379a6decdbd1c95387609281ca9c33112c2358e9923763a526f9c17702fa37ca70ac26701ad38262358eb89bcf05dc0be8dd71bce37326f9c02d006a00cc74a8e471bcf11ac6efc28701ad36f61288b809b7713e46dd813889f313cc1bb837d09f21a8437c87229b77179c38a86830ccd36de2d380e303ee0a9c6e94daf9cfa3a149518e709b5701f40468075020d368e8af86f49b43002c6cfc2171b3e2e0442d87bd1b4208e40b58e229b43216c10b8d9f17021ef40468077044e08e47364b81809a2e026cfc85b1b3e35bc1168d669b3f08cc11c8e469b3b4f3c7368e47043a35ba6cdc4fd09e612126c3c5b10bb51d463a8928e9703164c14381e490b701bc2e4c105011900be022813080173ba4017800b020a36ea017c85b1cbe361c0198ea5045e00bc6f3805b0b92020c3b187dd001636ec1c08b81009e0ddc6ae8e81057209248a8829915ba10a478a4d5d82f605f40dd807b00552e0642d8e5f1d8e13ac27e846d005e379c0058dbb02ee05f46ae8d870842016c5c0879904ce035c025930e9abb0e041b7817702fa010c14580d69703216c72f822f1d491e662c280410f3246f242dc00b1b7605ec0be81b9009a00ac03c806f10b6361a2e4c4250842366c78a8ec71e02) (q (ReplayFast.packedGroup 6 0x1f961d387e506213abe0e7828c8cc3198432d8eaea3ab188414651d18e124eac1308eb8a38f111432c85f0a383075418851b58be61be413a81c106253b4e35d8830856f3b4c15b8e62a35f498c238519f8ca640b28cbc52724ed464e30e8706a30b036493b497186e60dec4b8517f8e1e45c68878192a0c31c3c8308192a2c714a432b91629ddb0ee4776516f8fae0f8a8b1c0fd24ed45660df8eb2a2a319543bc5143841644ea896d37f22e2338288bc4e326a53b0e3328ec2a1db1bb412e8386a1bf18dc06c92f6a0af18dc344504d8bf6095c13a4ea981aa3aa2823ceed223d40b62938724a043073c2f986a30ee52b5e16f87ca81f703ec56b4fb382f60bac8904f33873a3c9488f4f2da0ea0c8480c40d1825a0342792d13710993c863d987849e3313bc71d4f158d620c4a782c07704213c0635883149deb04ac096802a9de30d2c6514eeda2560f8a774c3b91042444c1f14ee58bce0a2a76cc3a706f60c141444ed3842a20fc03984f2856f0adc41f8077033d3b3e1bd836d0625325e64b814314e13b2e17686a08ea31d4431c4ec786260c5402881e48fb31d643ec4b898bf62e22761c3d901fa458275cc4450be13ace175802a9d5f0e9c890913305da15ba754c50703153a9635183189cb71b4472d4ea18882110c1324e9587b21ba436886cb1d293a66027843a9d2b44cc96b83869d23194c29383d526d21c9a746c18705193a261ec91609d0b0bb41c34e818abe156c36e4e7d8fca0c6273cc387226609742b74e7580ee20fa738c1dd051939b601281609cd302741324e6783b60a32731c52b07b61c9a72fc6610add396e365856e9caf097499d4e559ace3142728c65b2675392e1e983869c8b073c3cc83109c7709742f84e37829238ce28b81929c5317e437a4e1f83ae094a70ec25f0f55386612c910a9c2b18dc15547e586f60a42352c6a50fc938462f583869c1b1924327856e9c130ba49774e05839e094a6fdc521090937d61d381dd04b20a2a325c64b0ca215ba6f9c507274137be1178e5490cb0e744324deb8dca467a518c5a31461379e12193229bc7107c8c94ddb878a4d6a4ecc43f13b10c0e2cf8302887315d421c4dd78a2e4eea6e9c39521d9152e1d392ea807b00f42a54dcf80f64bc26e6c07124953726031923c8ebf06dc3af474d836e1d326e3c39927711c3e28c870e85f30f0417c4dbd8a3a49da6ddc51d118536de1ce81849b67140495e4639807e18e26d7c06b23f936ae02993289b4f01e497a4d9b844a45425a1c5291685364e2ca83329b1f015497c4d8b8a124e5a21bc4372469360e03d925a9af30f1c888886b0a321c3c0c986bb027613326bac48b0a6935be28c885d10d24444435875d032a4dfc14f91888e1f0f1c3874d6b873a1e0488a911f24da21326b3c1231acb0e7488f4d6383fa480217cc51505f1358628f83d50e45356e28c911110d6064c192870e96870f5c07e819e95d7144429949d9a36a11ba4b8c2eb0eed24b629383db01ea1c9c3e384f292531d0c8ae49118282440a47bc50f0a6523d66da8db309fd23560ab9250918714042a244b7896e064a42dc37506d20a2a410c5170286064a40ac5130dca14d48cf880d0c6e44448f880d90329202e21f85050c5211ca3f3c5330f7b467438747ab87a240823d1c52b07b61c8a3d0c6530ef11e661bd836b039e0a2a3bbc2bb057e025c9174773874e437c1894763874e073c86f92ea8ec306143c488690de91a4603991f28c8b014c9a845818ec20652279c3db235d0fe6231846709fd0cce0298408860715cc3bb42a18286051453a41f98b1e49720fbd2b903ed00ce19081f8805b00cc016885b1afd05962c28302805b216c0164059819a18aa016c0331b42016420e84271aea10b46c181651aba1ef40258d63009a359c6b7802d1b161914951402d80661ef46d0805902ca3574063817b00f606ec9ac800b083a109c6ba842d1b0615dc016804b1ac601346b382a11b1e163c2f389710c5d05962138d75085a360c2bb8d6f1af219f420e8d6b0b4645bc8968d61104e1f7424180751ad6168c20e8d6f02f605e46c587bf053601940fa840b1aca0c740b2405980661ef4080803300160ccc02c8d82866700cc3de800b0306230c01987bd00160ccc6c1810100b10cce019800b0f7a35e40c18d751ade368433e83331aba35ac080916f1ac10cce2bb8017066620a495185c51b16168489284bf1b250cce8be914b0aee00b4025804d07f2358c70e8d668607010419942a18c720c0c9834293820a09220b8c0410b0a46f2019c171001613f42798033011a01d43f3848480670404019841d001605c402cc5af0b0e2bac6cd40339b5604041508d5d0066017c02d8dce80670ddc1508d5d07020ae4149817d02f6016401581b90fc636ac0b8800b24de36843d186810b02375c7388e4b053200cc47a808308161d8c76c87dd239e48f42d48ed28b0306e40b8800b24de0a846ae82931b4200d404187650ec6452c3ee85810d22112c9a083f711ee24b2348cda1054235740b8800b24de06e42c0803501061d8c3ee85af0526161c03e817702fa035c13386910f32102c47b81f703e616a418e86dd1ccd16060bb817d1c8a1eac3d0879880b336ac0b8800b24de0a846ae82931b4205dc0be805900f201d43f393c50f460a1c06b844b101600d404187650ec6) (ReplayFast.packedGroup 6 0x524463254bb8222461aa5cc051051152de194819282af055c5a14825836620940fa54b587221bd2a4bc49f09fd1a762dc869ca2ff095c1c987c0a09b156c2c994029a9744547144d0b87a207f41e385191ac645fc19d4b9fa27a179ca4b42f784ae0e6c37187b10f820bdc8264b899712343c5d185fd1a952e265cf85f917112e7e6858b9ea967374c4e154b1875e0e1a986c5d3261952be2c9862aa95b0f5429394a70cb21c9a9a2c3db0dd205e4899914d0c264d12a55c7811ba552a62f9828ca94f149c2b78e5b0cbe1c9aa3dc3cb074251eaa52c2f10675475e27191d6a94707f41e8913aa943128c35053b587ae03f49da549f8dd60bcc1c3549da22221ac896549ba8e644dc9b15499837206ec12540d383a2034c14654978ab6199aa4ac3b50776329aa49c5d70d1d52461a88cd2a3ff0f548ff548f8b5e15baa46c5050c3a4af29dcc49b09594dd639487a09e434dd479093b8877b0ef45e683c11829522e0fe82c2a7170f440fe948b0f2621cc387937f0d7618dc9c5548b878e1464670819301b204eca44c7ab06f6358aa37c65727314a6e1ce946e85670acc94d5487868e328a716c58f1c5951fe144859328fd521610482b8a9070bbc1c35481851601340f3c58d03cd3a263328e88a8ff011c0f3547da22221ac830837b225951ee12c884310de1e3489649ed824a27b2a3cc58d051951de33686f485530f0c154547586a63192a39c3950252447a421c39d0f024454421512d878e44b271bc3bf1c6d210e6db88430de951c63c0911ea5fb015497e546f8f02445488f8301109951b61e583e8a8d7007c13254698b121acaa33c8670eb6374a37bc39d0dee36daa32c28f051601349905463809a012c1884e5fa4a2353213ac38d04e9196e32d8e5ea8c3175c129545f87565014384545da36650b2a2dc3ab2756516618a80510625515e0228248a8ab061c5c08316a8a71cb48ae54518a320f1c0c94ce1878e3382a27c04908e15136a1680470621512e7788cd2a8934efc5974afb95f631ec1a68b06a88f195c93b54459d0a15baa21c62d2809342e3018d0aa88314ac07e943f887e199424240c184be03048d5543d8b1a162418b543b828a050455454398c6e036415e5437a2920af2a1ac5690ac61b72316c58f0c5950ce12f937ca86306f40dd82baa85f08249b580710579508e07d9422a1ff4dfc1e3851921fd50b6188940d03c950ae10082bca3bb1bb48ee54298cba198c2b7535b821a0c52193c86b26b61b941df8175222221ac670832701b21f2c12a82bea84f054c0a6802aa84b01dc15c5423857a4ebc104802a864f0f0428c870f064e064a742c6eb1d095086025804d062d084e15f82b90b6e084a94dc09d2535507e26584f281a3141c1d480d0a83b175c346541b894213fa8e0c3a9025a4702883d10728330e341f142a9a2221ed40c782a9027607ac19c4e1583d63852a0bd1b70d6150560dc81bf0625504e351811927294a36242844525193cc6a068f31062150467508472a81f293c60a92511799418628c83c7222221ac830540d8622165c18a540b8c8a45d2a04c07902c14f5e21f84850c924f5a725c2e91c95501e8888dd6896f145c25b53d5887e4f52a02c3130b263b1aa01c24b04a601b48b654019d420e1a9ffc313062a01449fec11102614fee282861d0e114fe60128130a7ef21ac38753f59e4209e29f9c15726794fc61dd83e2a7df14940cf53ed8dca1b8c6a9526d85d249b288dc63b078a446c6ed53eb8f061df40b753e98a5249da9f3c5b90db14f963699338877b0ef41e28ca6a7c71cb49d0937aa7bf0f3c39883e884e73c8413953dd846a419a37bc7890ded4f4e1e183c515714c061e793d2813f13ec04f844526014f667a682351ebd4f5e242864f0ade4edc9eac59508d94f4e398919ea79f1e143d98276a60f16ac98353a18cb24e829e6c38f278f048c88f430786f60c1c14553c5874e0a34187818aa68b1e8c9a28778a3e747cc66953c3874e0c3c143818a89bb13741f453c19ed241b410e9044a5af0e9c0ed92d6a77f0d3465153bb8a4e1c9439186591cb54e8632f93aaa72f0e9c35786250e054da628c83c705d20cec99e917f8d7604ec8bf535b8c6e4dfa9a9c5b104a54d0e9b393419d7215ba25bc49b096d45c61e3851922e24dfa947c3c7251d4cf61748338a65f136484e4ea5873a3a92994d11124a11d861ce87609e4b3c946db46f790d21bda991c86b05f14c6e987823b1b094bd61d392f4a61f35c411f8ea2a61b173c2b7530b9cde089c6b851c5a38a176c983c5ad0e4d4c1618892f986f60a22917d22f1ec14bd60ee858906254bc60988310a5df16b436c41498a2e0f1c17c814922e11fee3fd9394860b0c141c352eb90ce1d6c6b352e1a03a05ac7bf52dfa44201ac0b052d780860a22966c8730f264942947c259057244ec06c8637251e3382964c1dd0ee54ae6375856ea51f443c9bf466187b21982944c3f1095949d628a8ddaa4e309648ef526f87ae44826fac61b1be9477e1eb91dea4db055c19e525d81aa3aba92dc52107aa1b4c8fc52518a3246b2925c45b0de948f606a92358a0e4af2917cf57043e3e02752d11f109a04647524afb86aa0d2c57d42b78a560f6c15b522185d60434188520187221bca8ffc6d30e4d47e63298726a3e70d5459751df8cae459a8c2c6372309))))) (q (q (q (ReplayFast.packedGroup 6 0xc5a53dc107035e0f6c73184f3249e29ec36e869704fe0c5a53dc2e90d964b3453d83a70ba23a6406b54e181ea06baa6fc1bb04914f463c08dc697af0f0c5eb400ba7a2002a759c1b90b263acc319427f8ada013406b802b074e09fca4f4eb3874e0a040ed8eb2a9bb164420054db8e62536a1a4c349150d536e07a92caa9b30f5436594a4a9af03d4a69c52d013e1cc40d75165a2ca064aa68c51304fa064a9ecce5b0e4d4ad637482e9256900ce0328032a06340c411f822927b140c6818821b04664f62818d031044e3d52a5bc5950d6152ce1d3804f00a639f2833c59f0b893c5678a9067047e3d6278ac22704523d9a5f7c68908e2175c9314a8d883615942524a7b8ade1ac40dc8316898b1314173418980e201cc99e409f8312149c329848509ce111c3988729013e5344a6c82170a5a48dc222927703420ea453e94d303163c5406181050ed252cc12884030b9e174c2b782ed29ae0ea418a86a314f652dc2898a8d0a6641e4406880f22224454881920117de05ac7b754d9875203240c59129037a534aa6bca7b150e144c546853320f220345e194d5a22246b2998d1331d673acc1c34a7b9f7a29ec7ef90991eca41940189330a9a3149c242844709ce0ea453e94d303160324a6854d39dea01bc0c38106a9a30ea4293818b1e62030c1b982eb05da1c9c01585b9082e1b7278ac3d910623c5415f5079853e0a6483c54cfa8c65084911858f0b121a22a66c2a72131503e2b2855b0d6129f60dc81bf14f93c86310923c831306249af8189019203c40818f2097df2fdc2438bee9e43149c0c48731013e503c06c81a1151a3c841a4c3490696285aa07c1cf1d5e44a43438375107e093278ac37b25992a366e093ed07860efc5e14a7ba1123d942109082831306241ec83b301b2027c0d083a902ee1cc432985270dd2040407880ed020629ec068843f0a0e11cc23784ff03164d440958ef5081615b42524a7d8ada158478a4a7b9b8229ec4578ef494f737042968769246e503c54694b7148a29ec53e848720e20a6c86754b794760b141a58a42951b42247cd8f65225a4834201908308421164546540f8816057c89694b3281e3c867908a44a967175c1268845087550ee7cd82712071508e28983b90b011a4651d8809157d0d261a48a7483130ea43748177226603dc07880ed02063bd432985270e4e027c34883a90dd205dc89980d903421ca4398852d246e4b34175802b03120754124418983122f7c790ca871d1b0f0c6e04189a81e4f3a04fc09f1e42149c329872907aa1c9ca1d86d10d960ea4374817722660ba41c394b30256508c0c482651cb64d9c0ee8e8c83130ea4374817707aa149c3298729296604ac39386cb24b612941748387088a0622a3ac2e925993c862239474813f05dc1d486e907aa0ba41c38729287652cc790809e82cb115c0b24f2181e23c82a59c3a907aa0ba43298527259a1c9aa3ec18b0056139408b409f81ee194c29383d50e4e1b2c92d872902ee0ea437482e9070e51f409584a5013a099404f81898bd60624411547d85d20ea496654758ca6149c242543b8e520ea4329852707aa1c9c174812d2599503e9f68a11a81e284c1628a10a81f0b241678a28a7db144c1dc835aa79f3d940b68fdea59b0c5434b8e6ca25b402c7b281671fbd3c8609591ea9e03143c8d34e6da81a3c0272fc01f1cd939560e792209c5b21ac888825907a244b26a6cdc722565062692c0af0bfa4f3c6e34ca187760ee455c4c67815e17f479049ff878620823dbc1c305a23f62170c2e128750ef6105866305790b86170915d034a06a463283cf07d20e841d283bd290e1eb4608947507861edc50043bd93fe2acc607834707860ef46504c63873a1e0488a8db70dea028ca5447b79ba61dfc3c3d111104234e21dec7ad1a6e0bde17b882085c335341708c651cbe0e941f483cb034a06a463187b70a320ef46ed886f0f020d1ca5943bda81e267417bd4ab0f190b860d281a918c60b8463489b114ca319c61192510f1a1e0472a42e183520694692836907120db41d082e101ee0afc31b8e5f28ea4dfc28c949d10e61dfc71642e1a7da53041de82f7140630546538ba502420b8412b8787223d34961f483cb1a4a397e1a38ca69a4b397c6528ab7182614646924e5f8f6e146472f8ddb281e267494d878c9cbf21bc43987811c5b1e4c8d694b28f6f0d1c53842f7a98251d428c8e2d05ee32943db8c129c5b14645a38b691a4b4b346ed42f79a4a376c16382f710dd34961a38bcc98c727fc5598c631942397c3c6878128e634923dbc63b0a3205d417083c10dca0b1c8bf825710de1e343db4d4da5c60f241b5836d074a0e8c1d081a51a9a11dc7168c6913622994633947d16b138b66a694751c5a52dca668ba09c5b30446a78ba10bf6095c71682ff10ca280223bc1fd08ed44d689a86f4a99b0b1c60a899d28fb4184a3e54b798260b1c5d1547592c228dca3a8ab69a9b35344ff8ab318c6374c830877ea8eb519c3ef47b78f6e1c4ca5b82aaa87751d45974c97a876325a09cc509027144f62c3913c8f87009417787c2a997134c84e54c98cee424aa63c5230e49531617f82fd1fc5530e1b48704a98305cc0ba8960a8fb21743ef4ea9875a3aa28b5c07722d527b609089eca1630f44a3e4e2da16238b485554bf854e41b2a5ec3df2923) (ReplayFast.packedGroup 6 0xe7c24086570d0a041c967847f08f2103caa6843b009e363c76380d722b20ff4234831314fa38343f191b69d8f0094013817d1d0a38342ca931a8dbf0f940d284810cae1a1431b809f10fe3c5436f8b01944e288ca228533160253544064e11a7f2035a36fd18b0f8e4cf21dac3bb076e0ed45ea45d1a842035a240c4810a5a174470886df0a120eac37c94151d8e03c407681011dea062a763c3ab0df2505434380e7020e061ca2a83150b720bb49d646df8ba214b42408e110a1205dc1d586e70d1254cc2d785890d5a1b7c07880ed02020b9c0c581111dea1294a6d840b0bbd1b7e2e8852d0902384428495330d1216242d7953d0d5a06841d5954d013e039c08381871e620c44a6d85d704864eac8e884450be21b7c6fd83750a1a4a9c36b918b225a3b1c83c8fb705363f2a763c533101a444452991ad178655145e54e11835e14a407a8107090a5544222801d28424eac37c85af0d11183629480f524ed174624084fd8a5a027c39f4481890217cc016868725ca03c407b80d9034a1cd41cf954d013e0f9427e860d1cd23a142e88f1504a203641ad45d18376545227ec27d09fa48ec20d85d12316373e265933c89fb21fc27e8e1f2a4917463b495190ba12fbe7b5841f1ee9174678a835a89fb09f42f9802d042245b470f82e91c2218ca240d2e5090213f40808bee89fb120434485af25ca0e7c080868909fa11c4a6d85d3252e4d04939831089031a242d792e501b2069439a839f013e12042eb85d10816373ca9e8ec70d4648541cf81a907ca0cecaa494072aaa14cc51d94e7101d120634485af25ca03c420d848108f603b407b80d9034a1cd41cf954d013e14b408081a9011a535ca6d85d32682505c0ea802b0942142ca7682e6a9cf1e046b59552a82f0c4c2859416a9af16bc43f85df0b1a533ea8f835aa5cb0e7caa69537020e0f94a6b85f30d0e00b4a67843f017e031c306861908d637ec20c843b1b060af497254cfa9ae1a1c0d481070e6a0e7caa694cf247748ec21d54cf803e09f420d8dfb299e553aa6bc1a9020e475c39a839f0d1216bca7385d70ba654f4a318407256e007ca6b95390835555ea668fb71f960a6c7de54cda0f2533483255558a66203c88a898d141653fe1cd86f2a9cf1a2493192b7299e035c9fc94e686b7289ca7f8a23078e0d6aaa9cdc7153555460d7852924ee1214aa7c44701ad55362969236aa5f0e640c24f55847608e41168f54a6d30eaca9086490c9e4da2513c5110a26289aa22ca230a6646749bf43738756535c06b8373288953ee1b4833ca88b0eac00e804f29f601349d584eb0b3651129b4d3ab2a5d25f64be9369129d2616404898488334cc4742841923cd007e00f801701ad552e6e38b629e333c6430f8688aa931444289850f1561551e89b8808aa8b0ee441055438f0236dc05183a7051e0dec6b5510d9ad636dc1bd910caa832b84574814915b154fea6d85de9e330e9c34395211e321cfaa9bc4f109f6121278cc68523ae16bc34395371e3253e28b2d1650a6951561d486170c161be4a2a94151d960944a83c5bd0add48ee2c88845081248eca83553d837e4d02a9dce851c19543e6fd841aa6df29f4a87807926de05440159539888e37ea9a0c37b05da4d02a96c4ff29f21ab4a96426384c617c2a97c3a72a421dcc18a81dd2a5d52cea598402a68715bc12e9342aa6f187c1d385af090a5484273844529f154d62ad841aaa670eac38451b1a36221ca3dec7bd0a694cfe99f880caa630dcc1b48312aa5f0bb470653d587561924327843f0a0a4feca7893d529f6101aa96c029094954ae28883bb235154860dc9520a9ef53dc39f55298a121c22a7bc50929ed4c3e1dd8dea9ebf3d7c987551fa9d2547aa93c4232169549637686329c9705e4725531b82620c5a7afc23926353c567af8f14aa470e3c0c25521837a0a2aa8fcf65046640e29f8c39127e154762c98632aa3749cc238547d87523bd48ac947caa330944344827d22d9545e40489a2aa2b16f49db4fa584da09ac7d254e7a87a539aa89c16b201554468c084012342165418b550f85d24cf419e824322aa0c4aa86d4dd0d113d8e7b1822720c5542e0b59016a477163c91d8632aa1316242c68312aa0f014c18b55058d8a3332a81d113283154061c7838d131952ce02a94b28fcf14443f38533078a0f044078bd31ad62642a7fcae91d1a289aa7ec51306b60efc1e18bd4860f0e9c18354fb803a53e61d594f7a7561c22a7ac5110fcd53ce1918afca9cf0794a734f5f847608e41108f5ea9e3141423654ef826250b2a76c823257153ae1d49159062a0c4c0dc8ef4a9d353a47ae82191ea553a61178223205d0596844909720ca40e48418f65043a0592a73d42d2447488c18b54078a26370429983c7077e2034a038c9e8dbf05dc39f86df0a1213faa72c3c329a1538e0dc81bb049d537e1b98318a9b706e4a6f54d7a8c6035a9e5c0c700553f3e2c98fce84fb156c9e541918a2609f40c854d387720f8a8d7c0290add39e61d38e789d67127c36484cc89fb46bc344409f8ca6149c27e809f29b649da74cccbd16f2371c4e944fd89fa194c49694d294f731fc71b8ccc89fb14b432994d7013e1cc427e8e63035d13f632987310e52149c24284fd088a111c206840f081648dc53d84310d12022c37487191ea23acc0d784f32366)) (q (ReplayFast.packedGroup 6 0x393c6dc42db848e3a8c1208e7f03e70a6c16d41ef848e090473f80e3083a1f1c78f83230b523a8c10b8dc903ea379414d84831e35038e1208247042e0de41bf85c70fba07bc73f8ea301c638d40f98553085e3c7c19d9369256107ce12381ef1dfd038e032832101c607cc16dd36f1e3507be2e387dd0482085c3d481ef05b6168c18e93091c610c766cd85a3063a372c2a98e3f064607d414d84831c790c762d1930885b707bc1208e2106fe0de419c82170b8e1ea49328383063a16e42da8e8f05763a1c1928e7b085e2f1414f82da863b0c7403786ed0dd606e42b785971d16476474783250d261b1c259841b085e39ea18ec5a123b23a3a0f7c2170482171c3d48ad11052452c0f7859d0b46486a0f7c2170482171c3d487dd0dd61ba40f78e251b36491418e8df10b72132c3704df1842e171c3ee91e9020637c2712c241042e171c3d48ad11052452c1bc837f23b20cec90d85b509f613c47128484a437090402386ed0dd606e4412856f1ce6165c0eb8e8b0c7247d46fe51d98aa639ea0f7c1ef011e1f1a16dc1031ba107be081921b042e09042e387a915a220ac8ec87dd03de0b6c6cd83231be10b6e73b82170cfa0d2c16d41ef83de1bb437581b91ba20a7c74385b5104a15bc739859300023a0c22b8e76a4370dfc1bc82410676023c6434e25882a486a3d4c7dd06f20dfc737923f1c4a1ea419d8eb123d2018c6ea8e9f278b130490d534b8b3247223d4c5531d3d171e1208247042e209c3d48ea31cde168c2e585c70aee3a5c4128e9b0ce216d475547a9904e090410b8ad10f51209637686eb037216642b747a9848e1ea478f85531dfd1ea6123824126963b141f58e7f042e1bb4375837906fe06e435d85a906460cec9b4856f0ae2164c2cb8f171e3a1a4c4128f1b0f524dbe14c84831bc91ea673f83230b5201bc10b81f50f52201436384b326b64492412c29b0bca20929b4ce7f06460e0c1bc85b505763c6c14d8bc526b710bc77f534b9cfe1bb41c184fb0dd60e14278837909d20dfc0dc859908561a742b78f1f067616d419182bb1e360a6c5e24ad18dda1bac0dc91950b3215bc2da8ad0a32b1bb437581b9269615bc2ce85b526b64654766535b8aee171a9a5c5930b2e4d042d18e831d1619e4828534190b24a0c794533f8cfa3bca568d19526963bba24bc4570afa2b4424b533b84da46f20fbc063044a0a640fb4f9584da3e5216ec83505b94c9e24585f91b454c6e2d185c68ea30c043a841f78b4607da972c63b1bd54b261dc8513235148ee1cd85fb1b4519863748660a3a30f449ec51b1824635948ced14711ed438e0359284a0f305ac80a4fcb819611c27dbc21b20d920de02f82230105205e22e803b106e205a0e6c04103993c661c890469ca314448d893649c3f144c29a919d0e1d13b6276854496770e7ca9883e88f7b14443de4b0d800a0bfc8714b0180da084226ec3a109b92b6e0d4813095ab05041df94d0944f14bc8a2884c92fb359492c819292e30b4ca0c48cd85da50a44b8486387220b4c2fd911d2831213e30e87290e0120561d2873523251f9e308933a8eef1cb43d6470da6c61aa443146df80e64ef2327c3c529e9192642786c68c1f098472844fd81f250ca20cc2f329410dce1c0802d0be60dbc147435b878e205217dd4310eed09fe1d3932681d301c4074419182f6527a0b2c09f0a5a0dcc1d381650d06193c3249521032206a4a7b419182ca1a0c1b9852d04fe1cd40c880c505f60084098936885f70dcc0b286850cae381432782111e2a09fc39a8637013e2b6c59c427f813e14b439f837302ca1a1470286830c6e027c0d283e504fe3c545138b0112fa14cc8c5880d101e1aec43595430e1a2cea13fc6851c0a195c43f416586e60594064827f0d0e0bec28493c52a650bee0b281a909f909fe1b981650352027c29686890c3e1cfa0b2c37302ca14b404f87351e3204040c84165813e14b40b2873e83235384083416586e6059413f868703220404757419182ca04040b280f104fe03dc9de8373074e1a1ca90848101da03640d2809f051a0a3c1f281db06f616bc01593430322462c99e869726b5064625183a703223b2c35d87e729fa2b020c8c4a3061e045c09d819112ca2b042888533101e550c55f427f82ca0dcc70280f701b221fc1b98f151c0a069404f835a82cb0dcc1d39537020e47c41f280c5017a106434485af090254f40b285d726ae4dbc3b4416586e654dc08383e5018a02f420c86890b5e0e9ca9084812686033417d91f1034a099c04f852d10fe48dc2ef841d081e102c9ac87e304fe48840b2933d29d2533c51194cd2a8112062c492c888330e9c2f9860f0c360a0c016841886e7027c29684810c6e1a0c342864f0c921b7c37383ab0e6a0dcc0bb94f70376536c8998f1507663b1c46643738dbe1cd429694e10dbe1cd41d586e70902192432786570d0a1a0c31b809f0a5a041c0d792cf02f214a47258ad5246e1da4128837295ab11e434183ab0dce192432793d50a0a4fec205952c86e73c541b98019004a04c49e78adb161a2b541628ae895b72b6c76346df8902120c36f4d6f876e35ba36fc481020e1b7c342825303aa387c12894e3013e14b439f8657259e0e7c1f28d5d2a751b7e296809f0dbe1cfa56dc3bb078a2b6a763c51114fb4cfc29946df8902120c36f83e50352) (q (ReplayFast.packedGroup 6 0x89458c466b80de18e621780908c0f00043a880e31aee115c7af8b1a860700041818d7708ae19b431b85f30ea2038c3448f5f16310c0e000866d0c6e17cc3a8854701c60c0c2b986070d1218e422b881719c610bc33580ff1b6919ae58c863707060de415f887f17e60a7c6c646398ae619b431b838306f218e407f82bf1bb221fc0fb8e728c7317cc1c18371051e36b422d826f1715181e2a380010ea219b431b85f31d2e1a2422b8ce3085e3a7a181c0010cda17cc76284570c6e1d442a3868926b6338a0fac7e1106d00ee111805f265a20da000c54701c61bb41c184fb0dd60e14278837909d21b9c37481b90ea23aec71f8ee70076000477585930c564d9c76a869d1d3616742da8e7705763bdc777822505364a8c5748add104e10443ee8ae10d8a07d2000c03b04ce3aec71f8ee70aee0fac2a380e30dda13ec1c284f109d206e42f988b51de6000477785e50cd6167c1818829104e4a543038e9b0d1208ec46387470d261a9c77b8af303ba1a72000ce3f1dce000433c8e9a800300ec0dc86eb0dda16d42b781df03ba38fc7738dcb116a099c2a380e30b9620a44138e9b0002168c73b887f052a476a000cef31d76452c31c8e0b0002375477140019dce3bcc75d857707d61b9c77b86931182452473b81b310a20c8c3a380010bea2bfa460c37906fe47d419e48b59c7e3b9c75d854701c61bb427d86eb070a13c427481b90b2e3b5434e856f0b3a16d4777866b1dee39dc2bb837906fe0cec11483231be22be46bd842f1dc500ee75d8e3f1dce15dc3a8854701c60dc4373837f037223046d88ddd1dd6117401d914b105222d47798597260637248628ed5163a2b2ca268e770bf628c46bd48b59d7615dc01d914b105211741f583031dde16d46738dcb116a3b8a673c6e7163a339c771823f085e35ea6eec6ed0dce5472460ce3f1dce038c02681e50b2e3bcc2ad8b811dd63aec2bb83eb0ea2151c3738dcb1dc62cdc45ac6eb0dd222d48f48ef6916b10e434985a1104e230456588b50bea1d1a460c5f70c0623043a34dd58dd61ba48f44dcb84763a6a6e4c59701c60794023823f1af537161148e6e9b1b37946ea82251ba12f1e37686e7295d2b667818b8111e900ee01d8ddc95a30a6c56e475181c613ec274846f170211b22a3c41d0a8e1d4442cc0e3243d151e2a38e3f083a372c9398ec48f5338fc0dc85991daa39fc0718d8f1d46088c76047518a8e107456843f59b1a35b41c18379057635c411283f48a8f151c20f8423083a038c90f8d7a8a8f038c71f86051b0a107490f43f585362b620ecd1492422360a071c0e30f52090c0ec85bd104a0fd42a38d850c0b1084773454788462f1a1facd771c5e3b120ecc5471d3606e43d48ed503ae07642cb85930c0a151c1fa8243042e37247738ef31dd647d433c8e0b0b9644fc31c46058c0a151c75d46058f5206e470b45478f5206e42a385971da9151e1fa87a90486085c0dc85470c0a16f476a88250ae207640eb875110b219dc2e28829229638e40b58e2a90b33b1471a803508ae01746e24751a3ea383c37087510cf6381c3f9882f10b23a3a3a8ce971d623ab43a88e009c0f124422b816d1c0d1d4634987509c1f47d47074e39806a4b0a302c7a90372181470bc5991da91816302854707ea085c91f859303b2075c7648ea71e524d04414914b0c7205ac70b91f51c7148fe3d481b91dab1bb437595068c0b1ea412186ed0dd606e478b85bd0c09151e1fa87a904861bb437581b90b3a20942a38ed50c0a3c5a76ac7a904860fd42ce88250372151c37686eb0b4216ec302c5930add16ee007816b1e061b8471c45478a8e19ec33b8ea28a8f151c76285a11daa05ac71584cb0b75151e2a3803508ae4f221fac7a90486038c10b86ed09f61bac27481b91b0a35c42de88250ade35dc2b885930b2e074c0eb8d891b2219e42e58829252a452c6bd846d08ae0fd491f86050d52312a91fc6e71a2e1aa42fb8b528d4b4a543528604a46719f43388eaa8dc3130c91945bb8dd61ba42dd83370dc148ce37586e90b761b5a915d22b1055486e37586e927cd47a625f86d6a3b317149508836a34719bc41d4ec1904a16d478d826700be3a8c41d86751dcd3a3e0b68e129c7f06e471f4e4f990e0d2c65a4e3f8b1a38c271ec4c30dad38c637686eb291d38be2128eba9c4b165c7124e0f82da383a712c6eb0dce1ac26f8d23324c1377622e83f69b971074212842324e63aea6e4c16b1c5d366e0b58e38978f107c6bd4bc582d638d2568d2731aed1ea607182510b5e06e407182510b1a1bb495c431d8dce1ba42a1873a83df1bac37492ee81c7038c0f7831d0aa616e441282da863b0c74071841d09e213dc03787a9099a449408195368f530c740f780e30482085c0378047070613ec1bf84f70372041408191790056042408b87a70f523b547398e971b5a37642d092248f530fac20f8e2f1cee36c46ee8065247e06cc01d809323451e9e2cc8daa8b8f0d2c66a431d81c61074120837906fe01ac3e3833b063a13049e291252a6d0c7607181ef26960b6e760841f1dc507ce5d38c17058a33520f7c2471d46090473f81ef03e6040c73f8e3506420dfc1bc833907060ae4a9b86ed0dd613a40dc85b5104a15bc7738ec50b264adc78b8457178d07be12382411cfe07bc3d3921305b6040c6f28063020a) (ReplayFast.packedGroup 6 0x38e60a088389c5f1cb47c94e2b87324f1a11bc3c710410876917821d046e41f2712d03b04663d9a710d037045a086c9ee4e1781ee0af2707c27104d64232705c0011cb1381e3aa86f49c030004002826d1d35372e1c18dca9bfb126c092870c9be30dc41c18001051137a624d8123089a1f326f1c17306cd37861cf92e29bbb09b47cb43c1878237aa6ecca331ba5375689a937e9ba30ee44b84dcb80020a2a6e4c3c71d8d37169cd90c29b7f0e64137818498cf0e646334db5874a1cb41f44db182da3f526d6c3911c5136a61c891a69b4b0b348084d9b873e0fa26cac38f2591352e6a587d69b1b0ba4a16445188a24b526bdc3df035d357e0a194d095df0f645774ce7859e5062671c09f233d2fce9e8880e97cb451c9e34bc786da4f7a298c531228e374a5c5c00125fd2c761d7861f0e052c6609a818a95ff1cb41704af98e6a187c9c14aef8caa0afa432c257058e219256fc5070196062a56ec3b103152b661cf935495970ba41e483389467451c29b4a31878a3b1a4b9c3bb29e923d6281851f0e561512463c231043241da16bc26b05ae3fea460c3cb239915fe2bf933a917b140c28d8544906b040c7e142d7906a0b5a45ac105051921861358fa890b34ab425648538a4613fa428c39f27bd20ee187828c9073144c1df9164906f4bac4714827820a3e7a303c6071ac9209617483a726b9205eaa38dc68fc306d40db87c08fbb203c3c08d668f7f0b348c447a9873e1e9e1748d6a8ea703646eb47518f061fe4256469d873a19ae3c09115249636da303d13711c5170635185bb82323cca2bec0a30ec115ce08285639f46001413590888a8f10942bb803507ee1f840fb44398bce17ac15f43f58ab6158c3174385824a04844b9430395de048c4b641f780b6109404141f5a9b622f20e4c39b0bf61bd2071c26b0072116c0e491b91bed00ee13791a2800300ec771803b1c4a3bcc00080e325fa0dc41bf86a30f4e0c520f0c23b1b8900ee01d80010856216201dc001104a166407186ed09f60e14278837909d20dfc0dc803b1c7e3b5434e85b51b0a35b419d8d9506460fd201dc001104a16f401d405f82fe06ba01dc0010f5216fc7af8001104a038c6c782670b3201542a386ed09f60e1427884e903721a742da9233007639bc74391db053e37440b5816d1c4237f473d84c101d100ee02f88611d6220ec79a400f80be088c8d14001837200ec76a8571001e38fc18180010a8e07847628ea3006a115c1fb867b257507860dc803b1daa165c0078e3f060601f400085470cee078471c914b105207d47568f5f20a107d671c914b105219dc9f041e18002003c33b803b01c621fc14a83030a8e0dc41bf8e97047a476c133826f1b5a05ac02681e11e62061ca2e8e2a8077003c71f83030002151c01d86770ae607d474b8e7303ee017c6ec87bf09063b320fac001001e151c1818e3f007619dc71c914b105228c4737823d232900ee7628ea31cfe00d42be845703ea0fda007ce3f0606151c37686eb0372003c7648f17006a00ec79385b50ade165c79484391d06168c115805f010648b441792828b3b08ac2d1867d23b110e600781b90dd61bb401d8f270b6a15bc2cb8f2906063b2401a8e3f1e2e151c07182a50b8237a402d8083245a20bc21c85ba8077003c071838306f218dc01d8e83107221fa01dc00f1d9238fc78b85770606151c02f87bf1d4d003e0078e3f060600043a8854701c61bac0dc8b810b262f1c6ee93671daa16d401d84591b7236fc6d48da50aee1d4a01dc1b90b263b5471f83030a8e3b143ee8e971ce6017c429400f8ea2038c1c183790372003c76487dd0b2618dc76a8e970b820aec739829b15bd003e71f83030ea2151c37581b9006a003c78b8593178e37749b38ed51d4616742da8e7f1e360a6c01d400f860600d403e8e3f0002181c21d87510a8e15dc8dd914b105219ac0078bc7104e19a4833400f8aee19ac2a3800f26363a0a007c66b0606151c0dc8ed50b2e3ca421c800f0dc2366a335c23f0605181e3a8854701c62c3c2e0c5c11c7e0c0c0dc8ea31d4e08ac2c98ed51cdd170671f83030ea21bac0dc823d04463c5c73f8bc71bba16f49b343039c7e00043a880e303720c0c30385c11b1235dc5c08593178e209c6af8ed51ae219a42cf88171ad917062e087dd0cd63c0c413c0010ea2038c37686eb03722e042c98bc71daa15bc334859d0b6a36fc7558e87102f08946f147dd8dda1bac0dc8ec91d9a164c353c5b50add170600087510a8e06e433885c11d92164c6ee8ed51d2e099c73982250536476a2e0c59f000219c42a385770cd61704414914b20aa038c27d84f109d213dc56c466b80de011c07186388c0f0c0c00087510a8e038c37683830dd60de40dc8f171d8a36145c085931b723b542b78ea308b239fc2da8f1b05760a6c9ad8be48607151c18186070cd63b140818de5020a3a8c5198db88cd719ac76680010a8e1a9c7398e970cee15cc0fb84831bb11a9e071887f052a3a5c00086770a8e08ec8ed826f020a36b2335c04701c619ac3538f070a8e038c27d84f109d213dc1528e9f1bc228cc08288f48d4f000422b8677008e17cc3a8854701c61bb437581b90d4e16d42b785970fba39ec745806f085e4a148f68dfc8fbb01bc3ee82250c723a7a3eec5a308ae19dc2b9922b0b891a9e7438eab0d12)))) (q (q (ReplayFast.packedGroup 6 0x7840dd837106fe3b542ca831301c63102007ce0b049e003c2df8001046a03fc1298b1481ff003c11a81e103763b542b8824f10661b9c37482db0516010407f81cb22fa20a42e5866905f903fe0078235049e07840dd8ed50b7e0b6c145883300020bd40e3859b1d5a0c742e58cf310521a0c8be95371ff603fc6e1431da67e3ab2145c00107060dc47688e970b1e0c74136828b17050b6e000837106fe1a8c17f83131881093e00782db001e078412786a300020dfc1b88313037639640718ed50b223c0c74f8b9f04da2d7218ec5950b1e3b22127cf0905b606ec2ca8ed483c3003c18e8d89001e07842df8001063a093c58a431d8002003c2df824b03c20dc41bf831d06f201ac87183110122012416d8b0306a22bb21bcc00f06f20dfc19c80010b7e092c0f084f10dd213dc90d84cd16722bf459586c51e150c76000800f0b7e092c0f0837106fe069418e806b21c6024418881c70092042416d8aec863b00042df824b03c213c41bc86e906fe13dc19c921b099a2cac59c8a2302922bf20f7c55b080d071e373863481c70bfc784403d807a038c5a985f916b5038e30185fb189100f66268b5f0bfa31b2007c03d10660004376838309f61bac1b884e90dce038c0f79469001e0c74343828b0e92071c0ec86050dc20424929846d0ee2001417f8ef28ee31dc458a842105fe3b423b8c0011c9a39842108457161d1b86000838306e20a2c5768ac71ada1084370826d24c63932370d2631d91071e0008e49038e35c474d82330dc11d26a6d930c8dc32bb421092631d2d18160ec80011ad235dc3d78d9083b3000411682391ad1003e37388330dd2076400785d305fb1cf40d6873a801f07642c585870ab617843428e9f09f6003c43f807b01ee543a0f7c37106fe54240ecce310ace54fa0e3c0011c920bfc75641098002042473283011bf1042617f8e1a81c700f4419838306f2038c08485b1048a3c1408182bf0d0a1782084c83301c60de41bf810903071f1c19d410989f613c437386e902121cec342887682131bb437586e70dd204240358091035a069c39e815b0b9e174c8d74109834e4832071c833249213ec278837906fe038c0f78339048a21fc9b885e081c713c427b84cd1f5900f6419800106e20dfc0c181d904960bf40718311020a384c0008e5d1d4608b41c184fb06e213c427486e70dd213dc6dc8289100209ac01e8b5f16c226043ce81690246212477f8e350a861b845ac8f1f0a2214cc4079115109a160c3a440e385fa060c00081d9049601b4a4c8e5d1d4608b402280011cba06c41c184fb020604146f291791b723b9c0718093005600e41358f17021204340e38e350f2e1e6c03087710e8a37dc1f5844b20fe3b1217ec1830002076412594991cba3a8c11682ff1e3a040c0828de51b723b9c0718ed50b1e3c5a0ecc18300023974037860503b20bf49428e128c0b01bc000837106fe4a1418841d980023974751822d0dd60de4374837f03b218143e385b906721b62302ce7f06f20dfc78f833b11b907661bc837f1b063bfc26081d88307000472e8ea3045a0dc41bf8d8504a622fc1898f1d05fe2bb43028ea3000239745cf8ac704da09ac0c148bf8002094c6c28e5d1d4608b47738e3d117e39fc5e28f971e3d22fe45f84fb09e23b5443f858f26e23c5c33d8b129c7b108471e8ec48c0b18147624bc58f8e2f120c1cdb903063c5a71ec6eb0dce52da700c4c109a936660d38a909b1336042128ee29aef00046b4826d1b1135b67008eea973f00041c183710512060c6e54ad18d062e7a007c38306f20aec00083710516003c7838ad11dc610846c04ad19aee382c1368d6d15a23a0a6bbcac91ada382a007c0011ce63b246bb8e4d1d9a09b40074d6d843208bc6b648339066366473587c71c7939ae79c8efb1d6a20cc0008e6b04a64522735c0011cd636641198e93049e53ca77dcf131d6a3bec0f78f389df73cdc75a800106e20dfc7918313184e0c8c1928e931c8616c49584eb59d6a16f44198d9902d6390c9588f129d6b0de41bf833b0f8e0ce271ec16b1c8520ce78988331e6e3bec0008e6b1d6a08b41b8837f1e460c4c71e824515e938f637583790dd20dfc19d83390b5a38f2791c6eb0dce3c8a79bc0011cd61bac37382f505fe51a479b4efb906600047358eb5045a1bac3738efb1e4716243584efb83de3ce4000837106fe0c4c57a82451d260c8c61348339e26154c79c80011cd63ad4116837906fe20cc749824b067653ca419cf131e463ce475a837906fe16f49588e43067a0c943b48efb0cfa20cc6544f9786f20dfc35d833b237d3e4e09181809ecf0a3c145809722e501c612c87ab07a20e1c6b1802d00e217cc794828a9ebf0f4412c82e9000e3ecc0be837328c600ac0c4948491b70dec1b6831084ef08c413588da8387070c13b40c3817e4f2a05dc0c301750e1657a835116150c0e1c283029e6b164c3044f29828e023218dc01b06353c9e34b94a488bb3c9c22e8fa308ae3e7a22ec45b08ba42d2793d0cd1f52116485d4f1b8232441275dc2591d753bde17490609ddf4444aa24da9877614446d44ec1a53e203a75dc3d722cd3ac61c886b89d574fb435c829f1d8d3a9e1ea87249d1f14ac7174e8b87924ce2743c5111bb539ee1e292e49b6b0f3c6da4e779f7e52fc8574e6f879644ea71fc0c90511) (q (ReplayFast.packedGroup 6 0x1641d09521051217cc01682c903ea187c450866707ca23ec08086b38d663f4414c908083eb0e840de81b9051203240fa42c9837a06fc37483cf070d07d64a281bd03720e8414480a32a4217cc3b0889880b322dc0de81b900b2548488583af075a060a02cc071116e06f40dc81f500b20da41448889020a22e416682c929b6232245cc8f905aa536c45c4889837a06e414480a30be6187c0de81b911b222643b0894480b317cc01681bd037e2284444805891431b9ca584059837206f446c8059074e060a444c61f037206f446c89450c3e240a0fac5f300e222dc45080a303ea24943b080c9111107d6478861f123a0b2c08281f4914317cc45b81bd03720a241d783ad074e249444488a111fd01c603888b7037606f40dc8921074238fc4604071916e06e40de88d900e20d5445d4071837206f446c83df037e536c047800f11fa234c03883af030522ee1a888fd117538fe080828891b30eb471f48b7804622dc013835511b138f6670829f26fd01662b58561037a06e414480592a4102d601c80b5237938d62d491009c4b159c2b0949929b6023c2ec4e138c3e5482705c511274523be1c79046865306ec8369011216639dc19488ee9bf31c048a683ab0d6d37de31d91709bbb1f4c47b4add95ba008c1aa88ca9b3b0f4c9f94183928a060c44c4add928a240e44c8183128a22641d38adc8307240c0c18f3295bb06fc0dc8adb862617041884949a23e4fdc3bf492b834e0572474c51f11d1245628f939092130f7c97448fd874e382a474c72f1185239e28991ac84e305e413848df99c250e49bf48af9efe40740b38ff4911f11b43ea488581ea2352427c505109d1c46153829f20c5135e28887108767101c23842718dd20f6c8994183910a223a011c02329b6023c4954023804e239ca6d8103020a52640dd81bd037e237c4908023034e066415c8183067623f20c1c5670ac210742ec81bb037223ec162802920723e6c7de8271299a1a0484b40298986135a011c13b29b6008c20e8103037606f401481bf02b61eac0c183d5115e0ecc16288fa876725241d988e891bf237c4848920921f142456e490983760cfc47e48dfa9b6040c0dd81bd037e1aec48487ab067237dc36983b307a624844a488af11be23ea484c92111fb0d2c48a48e9aa06514246fc2c5220e1c3a469ce1311fa0d4448747558a260e8e1cd9326804f1d5401383690745217e0dd81b91f6e41123aac027079224541a389068d6718dc73b829f05363ee22e4c25710bd0426994877e804f009c2e48029003a06a409785610ada1b9c3598109120d172601383710747007401481bf03722b6c1884027803a06f401181bf004e0e8c1d28df9070e13ac016808d0be6035c38488150eaa17240dd81b91b3a093446547558ace15842ed8011011e536a1d1c9090b921d541d148798e2219b429a43a391d20e8c43c839f11a6526c46f475592121d542e4c1bd004606fc2e483868eab0f9c4848755020a06e47128ddd1f3a38960dc827104de4112484ce2529b6232c1cf89089c4b0fa40de81bf07ce0e1c0dc81bb1b3a3892481c903120d1d560168755226524ce817822520b124261a9890692071aa4499475587460e7c44c89450eaa2286a3388e28eab24240d281ad1142240c289875511c538960dd81b90492232a480c7d709ef1e0488a84f6911f223c0908900910b048c09288849c3712642564e13868e0d2c47f4e0b803a00a40df81b925e137e60bb86e7076244ca6fbc567037615b40df8339067e0f5436b48cd8e8245322f8c6d31061139e30584e70e4a138c277914d06da17c2273c36906ea453427385f08e43396c39044f18d9e22fa1bec1d10491051e32a872681f307f48c5407387960e7c12c8df700e60df41b983111bf2051a039c4f1079609641cf9133224201cc46680f89c0f381c7a3816d1fa5381e0b4816b1e8123361e5839f1bee01cc143831704b23a142c781010c130afc30482b881f3442c0ee804d119901ce27880070796448412c839f22520a240ed807322b203e41094073873e096414483cb09e24c542c98e85226650a48f880731cdd37de12c84f1073e0f2c6fb8ed906e60e1a6fcc07500f60ae26fbc3cb09e2012c7d99240846b3d547128235047e3d3a278c3cb073e0fa40d684fb09e21b9c37493710e753796174936a8a63144c2984dc38dc61f126dcc3b7058a35326c8c78127991f9e13087e69b1302240834d85810a041a6bbc603161d35c62c491549adb19948f84d698dc21c8a5e2c025004253aa5cfc6cf0d9215ba589d41f10612c3e1c8911d07c520069ca8801104112be95684ae91bb096446e4b0384b2458446ec2b922623cd414448bf8a461c7a43bc3ab0e0920ce28f85030e461b8439244b7828612da400c7f90f1d1ebe32f86590add1e6e1408285070d0c86192832120d51dc66c78fcf08e11b862d991a522991a9e2f386a68c0b0e4416a94d288db1464236459b8efe217427bcdb711c6028c274c5f31b6511b61e3911110d6338438880d90c6e36f2191d0f3064641ea1c1c49b0a1e12d21bcc51322c90c7629384450cb2121217ec6dd256a1b5a0cbc04f032e102416dc5950e110a2e2d085750b85093e2888e06841f04140c541e189361c32007c00f01fe20ca0e3c049080503fe2a1923681c74b6419e820e801f000472c800f049e) (ReplayFast.packedGroup 6 0x222c1e78887113a1cb439192d5097e3c42443c89b112a3b5c440887490f7226c44a889f1dae21d4268889310f6225c440889d0e521eb444348818a2622a243dc89f11362254446853710321d7476b8875113622546e8887b0772144c9af8881059a0f8c1af8802911b1344449889b112a1234205888c9daf06944458d7d89a2224c07a88d5110d35ce37288029167204429b48a982ea22461f683ef0dc64b52401c3ef07da13860ba92d489a3134444881a109c11ffe1f583ef07da3b6c76b92d489c31344270814311511e560d088b289c3138426888910f2a0684454479587de143c25a88030f2a05d40c983650ffd22e62938898915b149c45c4197876214240cb890f00a6364c20485911cc1134626884e19136138445681a11129134679c85150966226c1f58f411afa3af4268842f1ebe35ca6becf391e821454259889b1eaa13447a68f5f1af93d5679c8f410a2a3d547afc53307d60fbc406880f0ffa1fdc25a816709593d56213842b1af93d3603795352391229e0d088a69e8f14a407a92469e83145437283ef07da4b5279cc4e111360fbc7848895113e21d428788f7101a1ff425a813b1e6f03d42794f09834222c24a0c89b128113861f783ed02ea145c0a18f0910061d5c3ca819306ca138279ac72b22b9226e0d6889b12451ffe1f787fe8b3711b42cd4f2f911e3742792c2cd07c5226e0d5889a90af0fac1f793630d52215a791c77f278d226e78e889a8807100c20080172a693c7e1d49354910f0d2c443437786ee0dbc1644f1d926a0fac1f78eeb82461d449e647ff9dd61ffc25a4f178be64502785c5f911c53c261f7814309693c1e1cf91e49e07061ca5c81349267149c8fc48c7918e24ca15dc3d103fa0aec1bd8d0a869f0d3c1c24efba22221ac71e4d95859a365277ad2a9230d3bce30f872926e53bae1f683ef0f89368e1ce8da28e1b18440dd44dba6c61c3443384db1dcf1f4c2994ed9875a03248984ed5868e0d2c61b4ed180ea21b2766c5030e11383e7d28e0e9d93319469386a91a9d3b161e8938c9d6b032c1d885090c3a4fec6f784731be6109c9cf4a339466359a44cc3cf074a141444c42279ed2089c83648798fb61f4c3ea886b0776144443c8b0e9d470f6489d4e9181e60af261ec5f9161d276e61e8121024a276a61ec9ab024630f272cc2411cb12c0e2c785e90375072e11881ca8047008c5814e4d8046393244cc023113122e601188b89177008c45d48c18046230271fc0231c7d1c8601187208f5f008c3d74b9f80462e7a353c0230d4d1b8601186e08593008c1644e5b80463d7a718c0231ecd02ee01180ba8187008c0614e2580463cba710c02323a138360118e3091f7008c47d4add804653e2490c02328f9241e0118ef48273008c09c48ff8046509a47cc02311f1232e01194ac9193008ca14465b8046196a45ac0232741217e01193d68c97008c47f456f804638322b6c02327c515ae01188c881f7008c07d45678046396a2b0c0231d210f3601193668653008c32542dd80464eca149c023275909c601193b6845f008c9d5422380464d620fac02326c103a601180e8837f008c96041bd804648e20ddc0230add00ae011802a83731e6c0f2406580ca495a02ccffb04d60b72013c5f320ad008e2b385610376008c0dc8e21042e01642ed8687004606f40dc835506a62484483910b004d06761178f608333088c7ab4059804606ec0dc8059044208b48194183844208b47a6405990be008e1498e2515ba016446580230ad6159c0de856d037e06bc0bc93b5079a060c0fa83af114209c41e98199033a199c36c83288307389475a8182879b2b7471281af079a22d43a143cd82f22b744658023037a06fc0fa83cd114122d64658023037606e412582490d0e22d2149c8cb037606e41498ea29c4b232c01181bd0372236256ec8cb00462b740fa8e2495bb06b456e89209d6b232c0de8023225206ec0dc829280b3232c011826700b13ab61e291188f432034299409f813e1e82751c1bd037249f40134add83562b7205ac093016937168618dc521b6108c7b9422b819648d210ec21d245e40cc115905e9d37194c8cb4e9390d6444428c8e9303253a5e1d392b49d274d3c3874e8380da011c2cb8b8a9cff0cc41958386806715d4019401580c2024c00a4e7385de4e12737c5690c5d39ae2c685af0862177a1f0c07b07c115fe2bf826d119d39963518f249cc30ec4a9447018b12161c3804e5d8036005c0b04e59808e4c4272bc3b910c539360bd935906e539268ce8dd29c7f509c5a14b0387a2096415c82090dce0ebc581935902f6520a581c3af0dce0f4412c8373231a2c0a717c38f234d384e205940a9c1f383c7cc4def8c3a3f2a3cdc0010f35379e0bc926e88ef0f4423b41d983b24c2a6e5c0011bcd0f8600083e089cf1ca42734d698d0244f20a3c3d9028d2f1600d8bc4928b0f248c541cd8b0a0732492c3711b95247630a8e569207000472447c382f61f0a47fc521251923f6a6e94b291f738349a148f987aa529a478c5872099007600e945a807300e46f744818b0e1202469c3af268923261ea93ba9183148c5cf87229177148c45cc3a5079e226245bc2f10d4122663968d691c5d2226290944690671ca48c942c98e5620ca0fac3af1c2501c606691d480b322dc2b58567037606f40df81b900e2))) (q (ReplayFast.packedGroup 6 0x48f488ed35122e93d6e7ef8169201508861108f5aa23308847b0510d82da3fb2884c28f0b260a227d4d2430cce3ea4826510794aa136c520510182a247ac73f50f7977a2ffc09489a0a1e31de43d186c90f5d438e2458e7a8fbb1f7429950c58a464e1a07dd05701f5198629186130c4a19845cf919a897f12fc7ed4e45a41a46ca47ec3a71c891656200859511f9247638a891ca1870cd41ee50b38cbe1ebc7d48e70a11b141456e491d923a2e7a840d3c718ad12ae29184aaa0ff048452044a99fbe12a4841507d8b1a1762835c5d30d11419e888886b19c246149bf505f88f2190a82bc17b283541461c5889aa09b09741474e3186f638c2823c28f051a01448f545818a26160281bc2f32709052e28483ad116a197c7308e130296153276ac66105f520b64168ed518fd40ce7888aa29fa73ef4878482d9daa3f4a145c82d051540be0ac815100553fee0e7910a9fa70d446134fd19a2e312c26d8cfe9f9f0d2c6564fbf86962f42152c2a51f6d3ef661b8cdb0d5233126adc3bb1ab620327dcc4e5262d3ede17483429f53189c30a81ba9f4b1b5436691e69f373fb40b49018860b000418242dd82aa0b748f59178963313942508b189f330d2c1a88c2a89b7049426d4f9784ba0a42350c49f0d413d9e91b835c9ebf187c8984f5586a231ca450c2ef11413d0668b8cf707e634c279cc35114d13c7e6c58e610c3e1d0278ec25905113c463548a68833b06748194f099ba6317277bc8db264a0c5a76dc1cf22520a3437c8ece9cdf157c73741358042005c09a4ed7a0c2203275ec3c7040a3a4a75bc17704b23c0c08788a09cfb44aca91411382260ae2713c38d234d386e08a94089c27189430981ba9c073344a828c789bb7350487b8c989b7f0e540c24da3911e0f8a6becd7d18b9364e4fb81c9131135f63548d1e9ae71cc49c345598e9e156268ec3d919c5342e29a9145101120f63c0910c8f9f38ac69046418d26190441e87ce97e70d4462e4adb8af6212635588490fa12536375918c90ab1b1c40287d0802b2154892400980120052352c0090d491d1600487448f9f00243e74559801215623e8c0090fa11d1e00487468e9f00243a7474b80121d2a4a5c34b1935251e1a58c98928336cc9a89176927b04840918c4e927710fc95b84ff07e2386a49cc3bf028224d6091897c925f0f54397919e82c33ecc0038160924f2e6440b8d0485fb3a1417e492398b6374c4fb491993ee245e8e187811217359c68e48c18fa614da458c0d91d3522ae08c88aa8de33b3c46d86a3030e52a437848ab85d20c54a0691551d1522a609d86bb1d162eda453c14119352296858880c914718a495e489f874e073c1748ada913b1704189489187760b348848dda8227044c4484027849e009c763489b859a0edc8d4489180ee0582446c39d1b4654ac337930e9117018406d88818f0244543b6c009073a35940c28e29021600dc3b6487b9ad61dea43cd1eb26f921d61748d0a90b31dfc42e8dbf11c5215e20d885580421292411c87927e1200e35d8e8a8fff2fcc6ba47e986ea41823bdc78d10de1c3ca2886bb02763a2a1b2c3c91ded002600483651e3a248a1f7c77f101a21746db924b0a690fb61ea86d307d50d960d288b100122504289877b07da21d429986e306ca203440794d122221e0409d83ef124e050c6e991ad127a242c48b87958da63a2a1f6c77b1282144c1f6800902e622444a6477b92821dec1af88748ef725042898533101e1e043ca818d07da00240bf889b035e1cb43bd47959282144c44d88750ffe3c4421384d88ef74f1c49c43ef831a00240bf889b1af50fb64a0851100120fbc1f686e502e64b52370c65911811556051948c8aa31ca4a61919e8a9b127c76544e7875e1b3c5cf822f0c4a077473e44e18c8e139a268c4450c26208a255c6d3028d117e1668b0e87d7149c43d418b875a03240c543638a4a0b740cf435da73e37ea0a5c7150dc1002626884e11102250400481a902961b9443a88a707de0fac2888533101e1fdc25586a30dca216408c885710ea0d2c0d088a31e3e22920a5c91907de0fb4372851125aa0d74299880f222a1bcc1b194f50aaa15442a683510696499c35540099102250437284d10012223443a88aa801313840d4800880271a8c56c40099102250427080090a221b944018794801322044a084e109a2222c44e800901961424006ce132579002608c85110dca0fac1f783ed00120034297880d101e1f343f4845f0be639846c98eb6801304642888009001b21644974009890e144437288030aaa004c00680090aa214cc4b9881106960d543be86c710aa1dac3bd8083029605ba44ec88b023222044a0851110b22462445c4e1111622044a084e10a221b941f583ef07da065c96a8ebd1c0613040b48e2691170ec456f485987d60fbc42c85329103250427088811116251c4a585091176248c49a81a111620ee428983eb07de5344299880f0fee05a4256489787aa4f9244ac64d09e1224e36983d505d204ec19e488d83421382445c4d1127522064a088811e11221e1ed86d324d921ee39187270ca61d0a43ac3ef07da05d428992d489c3226c44a887b0a221b941f783ed10ea13840d2888a90eb226c44a887b0a2235cc6be887489c3138443a487b89a2224c44d889507de0fb444f85231dae21d40ba851310f6) (q (ReplayFast.packedGroup 6 0x52a3acc53510321d7429687430f5a32a43df8cac829703643b48711118104b60968bf502de1d64096830309a2052c68982cd171a0e34964414b89a20c0c096834b1a26144c2918d9513ce322c8ff814b20a2312a096c4d10606144c29a880d222224440968bc90e521eb45e84bc9825a0c0c2898535101a444426889110772064c09d88190eba2f2470386d307aa305c1a88dd11aed381e59f8971179d2f2609684d106060ee42898535101a444448881930276148c374816f0a5a2f245e8412d82de14b433f84d10606144c29a88190eba486c1dc8351101a44444888193027604b45b686d307aa35de99c8b5c825b0c0c26894230772144c29a8351101a444448881930276036429186e902de14b40968bc9a3fe1b4c32f840b09b2105c23c84cd1f72415c24f81af0446384c0cb845c825b32a46ca89c5184e0324096430382de2a640b78a5309a205bc1818bc91476112455f4bc986aa2afc51187d90a6d204e2058a908fb30e444079115296a1bcc8108f3888930edc6bb430389a205bc18184490eb314b433fc6530273138439488bf0272531a224c52309e247fc31b8abb1476486c3ec844886071344291816f0a5a0ebc18184f123fe14dc409875906aa0d4433f8a2114ce0ba40e788b5062519fe1aa8637059a19fc79c8a230be6073c45a877289e30d2c53a44d189e214b41f684d0925b32044048b629243203488891ad18fd21e60b78a8689e313c45ef47e58a2614d44078781101a44447c993c701560d642c08193027a0022278c4d124b63354278816f09a22a1c29191ff197a144c31b8d7510261d642248b7889e305bc2688a870786148c8ff865f0da61ba429694d10276102c26c841708f23ee42669057093e06bc1118e13032e117465e413989e20da409c81ae89a305bc5438e3918fd04b6487812d0256105c43c892086073bcc0d7416f8fca03d446a8303034248ac3f280f511aa0c0c0b7892d14661342496c34b17a5139e5068bad102e3462181c7e501ea2354181892d0722139c07a88d5102124b6181816f0fca03d4296873f1f8e424c14f930f1ab123067e2908f05321da4839430382de0c0a261c34b18490c0e07a84f307b614b41f584c306061d0c46047e582de1f945f081a1132628cc5ec47e582de14b407a88d50fca1cfc66e83c51bd63f1c3b482a720e923068e88fcc8607194c205892c82df05bc18144d186962f2216ec34b17a905be07a88d5034205bc1db82dd09a22304506898d0a220e3416291a891830e3c2738d191b722eb2268c0f511aa14940d082dd02de2304703861f141a139c987838b0c6e26d48eb80e709a2105456e4e07941a39ec50248c1871e139c408c34b195d139e987952b05360a7c3b48fb485bb0b74181c0f511aa3efc0b742dd82de4dd407a81a111aa0b74181437d86962db2181c303131a486c46087da860720440918cff1b722e4216ec0f511aa13cc0d083db26ea479c16e8e070232139c1be83550605381e408835506fa25ea408c3b711de0b348f6416f82de2f7a228c49f0932105425d82931dba42d422890cc8efb1b9c3a093731b16163c31785690bd63caa0b7c1a102de39d429b416f81ea235441687e501ea23540d083af13a6476c30f8537101e20443c0877d1c0e04ec3b4816e9c0f03d49688375051e028c0828e07023206025a7cdc71ba62d3a3f2c53703421f9473ac80f0f023a62459d54b13751f961ed852501ea13cc46a8e75105a03d4279813b11aa0684917877d1165139e8f383db01ea0b740ed831d0fca0c5c27386f90f4548be4e9816f82de31fa1bec08906f935de1628d7697630d2c5d8522d874e20f2915c34b1321487e1c790819ba6420290dc3b724230b14a0c51f9a79a2e528fad3cd1ba62ed28f6c34b195147a69e68bfe930b26144ea51e787b6031405e810106c5476e66a8e7b19b947661d586af0e0547560918c2ea3a31e8c06c84f3098643520b7ccc5024605bc1a6807d26ae2c2a224c5fd08914736111828e88930b1c33f42638892098a8dfc907121d46ee0f48051009a243a8dcd1fb0d4d20f688a883ca35f21fc7494fa587420ba478390ed23d605647d29338a34b011c02288db25ad44661ce9326844f089c11c9118907b4cd441e51a38c7628c28cfc4d921a94556291915504a1467629091ff29b21eba826c1bb1c26413273bc67921c11ace3598e76a33731cc6ec8a0ca32f1a343458587081610542ef4fed9fda40640b38f72a32b2bd46e9897a9dcb097477246e1879e1b828c6d3a70e054616369894490a71ba4429517b966e25ec6b38b2285bb4b440a78363088e0b728b9c58728f1459e29191fea2cb127c1fc45e38abe178a8a2c6870b9e4514147515984b645e28aad30720f90df600c837d241945161bd825d067a1b340dd48b7893e22da1bec37d06c544f63b4913c86fb0adc1be51418cde433a739c1511ce544fe8b6907ca27b41f42d78250916f1b3445b507d84a241f412448c7995a2b5455f421f918e40e4832821f21293d8ea40828e84433d8c11c8220a137179c32544a98952426a89dc58f215144de3c588e2a1af156c969508ba1ae422a89ac191005543761e582590742450488484390c55435e86c90d70ce6437286cc66f0cf24362899c17b22f542a6854828c9bf717a46fd5121839e3b3c8945107a20e292a06ac50701aa) (ReplayFast.packedGroup 6 0x74e1cb8954839b073c1118eaf22764482050ca6b1bb2259a04cc9a11bb22efc7858bba803f0c0c05d81a5003e178429684d90a6e203c3c090cb211208ec8bd401f803e02ec29684d90606142c39d83cf07be026476f82d70cbe11e4429849f0f5e02840e98635000a434417f8c71136a28cc62a40a184ce085c17a8595039e42d400281cd0f3a1f2424080a128050b5e29191670e4e105c5e086cf020644fa04cc01f0176085c29684d9060614dc407878107be19e404c8595039e42d4002908907e60b5c4cc8db71801026688389a110fa14c43f28bb4803f02ec29684d906061cec0078631003e18d40998631219a43447f483010079007e26c9511079e148c76f845d0202041400f831d22aa20fc04c82288ce737646e38b3c860702ec339840b060623ac2438bed19f21cd41d2852d078a3b1c31b868d09b2427436f829f05364b8c2e78fcd20f603c48b648f38a5a467a475c0bb0ce6102c29688f290fb21f46ec88ea91e71cd48cf467991e6291a339c40b017606943398679090e122c5f58773151d19e605d81a9081614b426c86730a2214cc4078781101a21ac88880bb034a148433c8a4b14a618dc70f8ce11af21aec67a48f397ce265447987e483bf088c709828f051a09748f581df037533d626380d906b919e63398e7b081614b426c85110a66203405d81a515763bec84446738606102c33c867296e327246e38b708cf3121c2458cf48ce702ec0d4840b0a5a136418190890ce633d45048d2f1bb20fcc7dc8c6e8ce7435433c90cd1f8e433c33990cb0b0e10542ec4fc79d06433233cc6790cde432c8678fc5a3f648627dcd51121693b2e2e6868c9ca328fc6e38968990b28e46e3896297ab08bc76546dfa13a0a7c14d8fcd0dbe41ea525cec726fe0d641e28953278e292a5e0d0cf21120a7c7e14a5197aa2b5452b496ba11e41cc14c8fc487db294456a8bce860702ec296872d0eee102c26c9301034a4354243848b190a2b5454740bb9ca20c0c5e083ed12d602ec68c8a9917ea3aac1c88d1687db0c0c5e080bb0a5a0fb46bb4ec182d23b02783c34b06a230820dcc59303710c8635d83209783112c5e04e83a48646e2370c67b21b115e630d906a86171b849bd430586160c120e5c57903950d3e1ef834e84530f247834033845200ca120c2411d050cae195916a9ebf0ebc7af4f4d88563d32735c2590f550f866ae83e081f30f4407c4247848e39aa352c57b0d49396e1d38e5a8b3b10942ce467f8c763b1a05dcbc11ca202ec296867f15322fd43b98d18817702ec5e08f2b88163b86672848d1a253b760768bc89ca30c0c5e080f511aa35de1a58c8a978302ec24383030a5a2f046bb840b15222fb47288edd19ee0e441a58c8707da3aac67c4edd952214b433f877319f11ef61aa87bc9ca30edc1dc8a529c0f0d2c6484d95876e0eec1dc8a569aef02ec5fcc48b090e102c6794bc9820246fa5e0c0bb090e0c0c07a8ae988162354524c34b190d28a61a88c5294271ca427083ab0eb208bc27287030c2e0a4c5cf8eca92d70edc1dd8bf892230e4401348c18a26470a44bc0ed00551f66090897c8cd70e74335880e8ee70f14296864f1d8e3704a68863701b204ec2684303860632f23acc3ab045e1c12181c0bb02df121c2058cb4825b122c66a40bb825a0c0c3ec80bb02de1d643b988970772508c06c85130a6a20348888193027614b472886bb261e18dc7b348978a2614d41a8880d222246b4407911517f22f545e08c1d05d2342c9008b4b0d460d542a58ae88ee7292452b8a550a2214d4685880f1452445406494b506a217cc52083551d5e284a3acc7730a260ee429a880d101e44443c0911503260d443ac89a3132e263c9158d0b24020ba41aa897f0d46152c4b547739492295c52a89530a22342c1a88535145229043b9880e81771f641818351177a0c0c5fa88c11222225c2898535101a44448d6830301762f42488c8c1112e1f64a118911261e18dc06c812d0a5a1d046c586ad0d5e192a488c303025a306a460c16f2595225e181816f14a521e64268693107736dc47180ab014e17d42ff85588fb30c0c5ef4773874e1e049e6883d15491d660b4910486071d64096816f0a5a0c0c2888535101a20643ae921b06aa1dcc39f87d91df6424a3ecc5110a6a28ec55f87bd8fb2288a3b9c7590606144429a88190eba0d5490d880d2222394435d930f0c6e04b40b7852d0ee61ef4a11945101b204ec7b347bd82de144429a880f0f023ce451d8a230c3e3abc55180c9279a25923b9c5110a6a203473d852d0e822aec77d840b265d0c0e3ac83b7025a05bc29683030e7e2b042898535101a44440c9835502d62ce486a8f73011e1362181c16f025a1d641db87731582144c29a880d103244443ae91ad0326486c1aa813b195e3d545d6830316711dce29687410a5a355c20582cd265d1d6643c83c302de04b49ce8535101a44440c9813b0b0203642968cdd1bd61ef431b84d18d763d9a228cf1f019220ec48740bb8a5a02ec20584d91dc102ee20b850902ee1b9c290819708a213fc22391bf120e39cc05d43038c3e0ba47fd81cf06ea09743b9833d0daa08ba096c4d10606144c1dc812d0a6a20348888193027624441a88bd1112e2ef2096c4d10606144c29a880d222204b4488875924b6144c29a880d222224443ac94230ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d9a43ec13f259519864c18809138d0bee1d783d904b23ecc33084eb005a0dcc2f980c522161c2417d81dd0d5a196a330c3d904b2198498a910b018a077476a4879901e1e0451d8dc712c920fe1c689509077371c8fc8b7a8fcb03dca3747d9870a1ad61a986b4827f06a409f479d9ba6371c5af4773901a203c8888781235a2dc2388cdd31b8e2d72268c3a528d904fe09f801f09a21c444b28773157e514c56047738a221e743b987c9957629d424583c10c6e460a3cec5110eef1d243b9cabb0ffe28ea3b6cabd0ffe28f23a4c755157d1c46268813f0e221d243b68a0b0eee28323b6ca05138a122c71c47498e22144c00f8695101a44448d690b113891c46268813f003e1c443a4876d0ee6371c56a8b6c8edb144c3b687770f391f0600e802a8f3b2eb43ff8d568edb144c5d587ff1aa91d2600f87490eda2b546da8cae8ee7144c3bf87812222203c8d68d7519511db600f935f1ab11d263a4875581ee008a3a4c5f11ab11c4628983cb052a1a54406880f222221aca4e8781235a514438782591ba6371c09d86bb0e223a2c5b588d709161f945b2471196b6234424587e516a91a56289853289a313444b284d1003e0de4506851309a204fc299801f0a260f2c4069111293a46b41b68695138e1bde39a946c8d2b229400f44d1803e0de4268869515811b7e2058a928d2b14442bc8533101e1e046e38a3a8ce7374c6e38a2a89a3007c1bc813f0a2615e42688533101a203c8888781235a2dc46e384e7175e180e39a8de089a3007c1e5852d0c064444435949d19c2514446f870f01b204ec15884d08c07144c3d043ef873a0fba273cdd31b8e2d821dfc141077e1f621d1c80d101e44443c091ad1ba630aa1adc4db12b904fe00f813f06b64d7c1d18a0512ca1d544c643a3902e16542898a3a86b704fc00f835b09ce14442ca8a05074626322cac817073a4c9c5d3435b8dde03dc86e80a30b2a2834502896509160d6a2cac7610bf22aeca3d8d56827f007c09f83798a4635ca181c0f70cae4e648cb413f803e0f2c2bc84e72726102c12a813f0606263209fc6e302e6205c1ce8a3b11ca2e0c1e388c106f253d476387c10f02445409f813d0b4a1a5441d4579879609649c94531a0ae00aa1f6cdc7015e4fd213dc39b0c061b8c6e380af0efe1e1437b87cb0f6609ea1bcc48706f102ee6e98b52803f007c5fa80bb034a007c54c801f0a62344c56a85790176007c1f68d1922ae1eb464545798a2614cc40794e51d1a037406d91150f02072405d801f12621db40d489e68a63007c5fa80bb2602007c68c83ed8176007c0d2877315310cae5d98dd3132d0c0e1cd8603049d007e1818bf9003d0c0e00f83030176121c195840b19ed0cae19581a503520f9c34e880f0a66144c9808ac087cf4c04506432b835214442438533101e1a7420589de863f30644048b4885af2b0c4048a3e844302840e98e291575052e5dd8dd3133d016618f8513031a46b41f68f0b1321007e205801e804f186c738401f91e6016405d801f0606052c01381a514a5009e05d81a901760c0c00f8059004e052c11081a5073e14dc40787810e621c42110c7312335009e0a583c51d8e18dc11081a9004d08860b281030ed21652013c027034a0282013c3c51d8e18dc32786bb0a6e203c88a8781101206941f382d703a628ec351824f004e105c2f982210af2173c47d916d08321a847188594844346543b48595020608820a5c731031a052c528814b063e06a429b880d222251446708061078e3b1ca7a85a5101e44543c08ad5027a23b443c8990863f2b545e9414b8a6e203c398814b03520f9c8cd831f15aa32c218fc31f0f0220f456a8b70863f2b544e4414b8786160476386370295016605d81a90ce614dc40787810176069400f87310606016418f832b073e1c441e4864f078a3b1c35d8637128a4ce478285650ab60594081864a865714dc4079115034a1cc4050880914762b040d281d30742193c1e286bb082e009c3438f63277a0d5a0e9c39d03a50c7e02c86730176007c39894e502760c7c8cd8537078646bc406431f87920ba499e80e300da059202cc6730a6e203c88a80bb034a0f2400f87310606016418f80a110120b5c3518a3b07422b04007864f078a3b1c35d86df02b2054472682230a620cac88086a121da02240e8874904a514c61ab828f0d0e14c408182508dbf0cf419f837b05de0bc410282030dbd0c7e3c081a50e620e7c18f87119ca225a441e8ac2863f0f2432783c51d8e1aec31b89452672080c0a8852102ca0224081915b0055016605d801f0ce6539409d80590e62466c05d83e70606007c33994e5027601641e185810a6e20340ba886b0fa6203c1e486e526fe4184749863705460b7c17782f1040a080c1b3831f0af20f3411191450d110c7e88a8781063e282c404839713010c7e6e3839d072a2d7a02cc217079219a41ef852d073e0ba499e81651cb2041400283110626136418f8fa32112016485a46738176069400f87310ce6306c5298537101a0f1c8d746738352294c29b880d07921cc41f38c1b078e4184749837b05de0ba417882050406268433986df879a4732339c537101e1e04339401f8a5a136400f90d48cf301dc0ad459592d614c63888fbb05363ed200fc0bb0352007a285c5b71e090c06512894f1e16288216bc84d0de6) (ReplayFast.packedGroup 6 0x552452388f70ce61bdc40787811b8e44542bc82d709ce2ebc3d487728ce723dc40787811b8e2034435860305f215e4516867305d20e7c6f08d6b0e6a28f2523c01f148e1bde1d286f6948f15e442c49278c060be44ab4603878e357a009c01f0026249a226c735074a4b8a009c01f0026180c0d293a90a66203c3fb852d199a2f7c66e83c51d8e134c662863701ea2f0424d8123089a4ec2301c6031262291c64d8ad51559180e4988a5111ee203440791110f0208dc6e98a870c0629a2528c52d155a302466687351bc23c243bf8efb2995004e00f8013124f2944335c9a113f224b44b24013803e004c493873f0a2219ac29a880d10d62a3c17c81a518fd2a3e0d28ccc924f5524493893192622b02493c927148f23dc406911110d60be411b8a74924f326c5568d43235a44441f74013803e004c4938a51148d297e6a388171739249e42c88f7101e1e046e387111d321ea45d54859924e350a009c859002629460d289d28027004c39fc1a519b9004e288866b0a6a1cfc4078359078a1e0488a911f18322f7c6e9884d0232004c5de466b834a336c33585328e7f14441e981790a5a14d46f5880f0c6e1e046e981a50e7e336c61b8c6305d21e6c3454859803e2164523ca4713fa26944968968948f25941e38d5f13f1216600f954910b2291c5604a4b907a203a523c01f2a922164498cc1b1a8a24b61e18d5e90f720f46a3485990b221ec47b8aac90f7203c3c08dd3157e48b45344859878e357c8e186a58f023c249168d428c931f5442c9418864f123429b43038d261a94324412d87760ee454e401f864e068443d812d1aee0c9c181801f0a5a24c4496877c926321ec1938303025a14b449687430f5a34641dd893113232e3468b88631a2524c600f8177025a21f400080071fa124b6193812d003e0bec2558d19171a21ec1dd812d003e2a6485887d506a2506462582cf10ea2c6a43dc303025a32f235fc513077214cc76094d0864f007c0968303064e03cc46a84d19aee32f21bcc0f70cae448c1f082bc864f4b2c181c1a5025a0c9c00f830301ee346454c915d1ada144c2058ee11a32344c8ab923b17190c9e0d4812d064e0c0c0968f2a864f2a641938e3919150c9e1e389e71c3e53446ec86bb02763a2c6254303835204b4181801f06f23462181c01f0d7e0c0c8ef836d28d90c0e18186bf003e04b426883268607007c18186bf834a1cd400f812d10f60c9e1e58a99132224b40b782f5171a345c1cd893113ce322c71583270282217490588e329fe1b0c35f857b0bee21224c8c9e728f6345a43dc73513220e7c17489e71a2e21ec54c4991953205bc496c78111810d864ad8dd314bd05be4f38dd3189502ee05d8986827317f41698360825b04b409c801f01e62c4a096c16f0272007c1eb80f327de05540a781a1034a2354096892d1322122c8f6492d803e04e41eb80f311aa06949f7814f02aa291a096ca47025a24b2523c2590446084c894882c8dbf2d949e6898284c3023c083416f8272007c1eb80f327de05540a781a111aa098436f816f1322121c0798ae893230df440885110a6a203c3c08dc712d70d2c4e2416f803e04e41eb80f327de053c0aa82610dbe06840d2816f125b33747058e988dbf088c7af42618272007c07981a511aa14b439f927123be195c36f82610d1a1a2c2e9863286c30e346a6836107d91946328942a92430eec4b848f387a2479219dc6511d9504fe5338971145504e619d813f027213c243ec25911b11b7e07b9436827f04fc09c801f0dbe122c2f8887c8dbf007c55d84ab10fa121c57586de90fb14d4304c51115810f3607c8a2485f70f440bb83ad04b203248989109129a0f341949142827f0cec4079115027221f409f801f0a5a18243be82fb1e7123ae1dd8ac08c131a441d680c9226217cca5a8abe867704fc09c8a8685f70ec428483d102ee0ba447691dd05f62b74149849f0d9a2f5217dc2e907a21b5419d41398a2614cc09c887d0c12144c4069111235a32a440c875d027e23ac6e88b6d101e4454289880d222246b46548dad003e14b41d68259019223648988001195a142441682fb27863c7a475c6090a26203488891ad027e31fa0ffc1ff0579237e28989208c13182434a46c9859e2bca304c52d003e04fc43e81390d921df428983b9101a44440ca80d90c12203c88a852d0e861eb485888de8d9321f4364813f027223aa056c1c3015a0022475c01f0a5a1df61e8817701ee17c4011877c91cb14249b983f50eb1235e1d886e707a205dc06480071d6e243a364c139027e14b43a187ad11ad04e643e813f003e14b436488e511d6195409c48eb8a2623ac289853307a20ec428483b90a2605dc40691112162440c0ca813b01b23d5417491dd11da0af41a186510d9a0a4c56e48ed8dce05dc1d883d105d20e1c12f91dd04160824117890726a9239609f801f11ca0f642558ce310592396364851310fa007c47288eb91a214cc4069111235a32ba472c3b90a261e84299880d101e444488a819501b2182446fcd5910122eb2304c3d102ee0eb412c80c91db2253488486088f43144c367d0b10f411b26289887d027e007c46f8523218a051c25587290d921b3c34a880d101e444488a91ad125a0f3476c48df827e235e66e88d18a5a1a54406886b0e1e1aec9bf86372222514409d8ce101b2)) (q (ReplayFast.packedGroup 6 0xbee00f852d09a60bec228c1970c3e032422e42fb8c3e2bac40789730d760bec1aa897b08a62c8a180c3010dce0eec5758ec7101a18dc435845106aa17fca518c088bff396c57044519d0e34f2180c3df0a5a187c4b986bb08a20bec1aa8b2a85f7073c75788fd10b603148d9933885f3004c00f82fb05f20eec28885ff0c0625cc76386c50c6e32a4180848b1cf629dc75d8bd28bff1444180834b19390c061c8932723d90be609f801305f6007c17c8603060203242ff86f086031eec575880f222a1e041dd8ec70c6e180c17483a70f920d5418081cf29460c4478d89a286030c0475d8ae68f932bac406886b1d0e35523ddcaeb101e44542888391264e093c90083550be61a8caa1876312f10be617c80c90bfe34fc2458e7b06aa302c59686c184b211da2ffcaeb101e44544b986bb0d810be61aa82f885f704fc009801f05f617fc4b986c50c061eec575880f222a0d5465680c924021a8c89081a1142d1eee1aa8aeb101e25cc36287a9138e114c64947a9a22a0e4490086f50d4617cc3b1954312dd17fe17d8aeb101e44544b986bb0c0617fc06486c10de11dde0d08a548de3068455f46c1874e0e4490086f50d4617cc9aa8bc5051e411c1ba835700ee4ce22ffcaeb101e1e041aa85ff074e282c59b838f220a06140e7811901464c122ffc2e915d6203c88a89730d760e9c1dd839124021bd435185f30a9651641899543129e05e41e98e091222372c8c542fb929617fc1aa82fb05f30be44078aea85f70bec60445ff86aa2bac407911505f203242ff81cf22521bc46a145ff87762cb41c881a11d56287217cd1150f020ba41d382f9039e0c4c18886a30232480488289fa85f30e9c596883d12e904fe009801f0bfe0d445f98aeb10321d744b986c50c060eec17c86c1027e06843bb838d071e26023bbcaeb101e1e041dd8ec70c6e25cc35d8511234e0d543bb82d31b8e26ca3bbcb5b169a2b1c2458e7b1d8a2cf2360c9730d8a180c36081a114ce29642458e7b11ae2902360c3bb1d8e18dc4b986c506aa1b044d389b312da528c2458e7b131d1b061dd835512e61b14763863715d6203c3c0860308a644143608ebb1452438c8fa46c194ce296450a848b1cf6528c83f42f992e61b143018aeb101e1e046138a6905f21c4435ec1a113690be653483d315d6203c3c089730d760ebc30f86bd136a0e3c0c2834f01460be22ffc013003e2fcc1a886030bfe1af60d08a688d3b06d40db8de3110517fe5758351101e25cc36086bd0a2226d46388905071e114c34e8a27049e17d42ff88488ee70d4462d475385d2470447f8d62895b1aec07c435f895a0d7c3dd474b88b63cea297ce8b128a0c6c03b91fd2859114e3fb87810936048c7c993b108a612b217cc28f051a0dec12d81d111fe0cf2056cb451b8e266a009c2f9002606a466e401385f2004c00f874b015a0684288875309161604301852f14de4c8c4064581950238e463c40ad8e960be4009801f03421d4c16b80ac83870b440e140ad89161444540891b078e387c6ba8e7b0b0237ac35d880d101e2f6c06c863722221ec4716945116e604ec09e85fd29162c141689319015a30c23a9ca850c06332a3a5c1a905f11d264048c0a87471d2c3ba42f980260be41d18cd90916007c29687410783134c86a43a3803e28340d295490a66203c3c083c10e920e8c03987731ca10e8e40787811ba60e8c5364749834a24c21e0d549078214cc40787811ba6371c88a8777052a1ea478588390e9239446af8359278e2e523a4c533101a444401187530e911ea6637807317511ddeaa483c10a66203c3c0877714ae357c1ac93c718051dde4968ac0878355246a089fd1aea1ffc4078b9d0f02374c630807312610be6009801f0a5a14443bb81af02f20f04299880d101e21ac3c0911505f21ea445989bb18fa374c2458e7b1e16307c5e18c8107ae03cc12c92d10dce05823d4c9d30a2214cc40791150f02371c6e987a901e61f247858e990046336a3e4cc3516ee0e9c011884319ad1ea666a848b1cf62f7a1e0c5111996273c2458d751cf61ffc4078bdb16e644541eb80f31e164584667863700460f0463c47778a2206943d486030a662034407886b0f020be43bb892714e6371c2458e7b145a1f2452147778c0625942888533101e44543018abb1e161ddc3018abb091639ec52947a9834a14443d489f712be122c6ba8e7b101a266c88891ad216227023d4c1a50a222af40d28511115229446ba87ff101e229451a878100e61ea2528c1a50a221b3c55548a98a2229442458d751cf620344078a4d22221e0470f94511ba622a2528caab180e144429994e50c9e203c09d86bb0f023a2c4914161a84a058241ccc75183a01cc5d741d383a638a21f7ca51028246b441c9111091634fc1f789f6957b2ab4299880d10d60f1c56a8dc126fe32644e080d90c6e122c73d87ff179647c45b34a51993a326488c89c0948f34fc4fb8817172d1ea66e98a628def0be453a467381e215e604381068027004c0d0801f002606a466682d719b9139e47988ed04be0af40778bc885af180c54340138026007c16b89d3034a2834aa4857913f2180c2998951101e445440486f712cd0b5e009801f05ae139c9d48533101e1e046e980f307ae05e474c825922c230dc6fa83a71d0a0ca2273c1a505af004c29681af003e) (q (ReplayFast.packedGroup 6 0x3c3c293856d205a1c8c381865f0cb20bf4317837b0583164c189414b8026007c0d49301155a291c24585131732342c3ff89fa813302640d08013013206a40a585370d6a20b40508384833f1aec25c414b813206a400f8ccc814303dc0fe82c081330164009801f01320694050850f0a66203c3c08b4f029626a2050c0a1033e273c5b987850f0202bc3f5880f26ea113e665848b1aea0ade2fe8460813314b404c81ae814302842878533101e1e0488a8b4f130902864e78b73102e333a04cc05900264c04050872d22ba004c00f80990cd6143c299880f0fee1e044068dc706be374c5aa40a1803e004c98080990a1e14cc40791150f0202846af8359056e28149938a0a856f1e746e9803d11c5026604c872d0266074c29685fe83a724f44d7812513d502662438a470a2635d44078781222a02647858d9282c32544404896681331e744fd4059889e026402c81610342007c00981d30b02143c29988df150d074e0e986510a1a2b545434161889e026402c801325960f6c0bc86e9003e0adc12c80f302c213ca15bc01f00264b2c1d382b70e8a073c3788f368e8b31fc1a68b0a8de34b7c12446df8e522c7427087a30ef216cc11746518dd20f647d98259074e2bbc9a680eb1c9a088c9ed93308b0316042458cca80b306a40d2801326be004c6da86510a1e14cc40791150d56016446389651e162aea355d301002519460d28013003e4c046da83ef87de2aac4af8aaf091628cc54f450d978624b453741d398f22b5454040a18a1e14cc40791150f02143424581d3014101662878533101e44544069111125a0162243caab12be298ca33848687df144c1f7448783a62aba227c0130dd214b404c82e9089e01cc0038de702ee06ba227c099003e121c3788ccd0a1e14cc40787f702ee0ba41d3801307aa03240d086df089e243c08c93950d4639843cd8312889f068406486df0d56194424d850f003e14b426987431e1a3eac6e1844f21a9194632880128de3121c00f8ccd0a1e14cc40787f70f022034662835f13a51a9617483d50d491b7e53f892d17b11b1688a87811d490a960e786e9074e392c12d83d505d205e487681dd03b6159c47f8e63054a13ca355cbe1125a2a22352c54b045e1b44102918a8ca30f546714487835202642438013003e36d442881a50ca219ac2878533101e1fdc3c0880d074e20f41af8aa48ca3143c299880f1abe24b41ac865113464c9c4cf4651874e20f460c44878026007c0d48db5034a121c00f880f0d4a27e2110cc0713363c2c605409981324d7c0094099803e02640d48221034214de5ef8451925a2a1a110c1a91999026622880990a1e14cc4078781029620343fb85368297374c4e94099834a143c299880f222a1e04009801f1b6a19441d093df013224b4110848b14cd02660a5848b013119466e9866a88a3004c00f8a8f08a117fe2698ff48a6f26a4617835f82e6126c9e38f9302460d7a286c9631ba6299a228c451090f14cc2898aac88a3203c3c0819f08a2298c6e9895e88a3144c6da930112461144229c9fb1ba6317a228d11913f1067e4e78dd3186102b61c6838b16c1004e0cf80ad0026007c6a2850f0a662034888954503422b0214bc2e9039e0c44a09854a83e303240e7912911b6096c483808504064d5a0cfc0ad0026007c0f8819f052e23dc407878106962dc20cfc0ad033e28321b3c6512912007447f419f815a004c00f81f1033e143c299880f0f020f7c41d40678a1e14cc407911524021b8c40c875d0fa620341db918902da05a4033419f93fa2e7435f8a5f1b72371c55886e7181a1e040bc83d301e6203c22882e90756392c8ee825f06ce14340cf88ff0a6e121c2458ced1a82022c32b8165077a475c3ac4367a74a371a0f8c1f110210a5e1a58c9e83e307c46a2850f06aa2834299880f0f020ba41d3910502320c440e78b3883e311442878533101e1e041a8921f1371019e35588470e8e1d7c3a2836703e20a5c033445186a2318217cc453169104fe07c8a22815b004c05689730d8a180c17c813f08a217fc0d08a748bff04fc00982f9015a114457588190eba203c88a89730d76180c1dd85ff2436506440482cf0dbe1bc41e888ed23151bc60d08a528dbf1ddc07c81a1144917fe09f801305f202b42288603034228ea228caeb101e1e044b986c508a217fc6e389c48bff2bac40787810dbd139e1bd836d0629114657588190eba203c3c083bb12e61aec228921b2832371c167897b01f22682229c0f915a51146575880f131a114c5c843018e9a1f42056c2f90026007c4a5813f0026007c22880ad06020ea40bb83bb1d8e18dc2ff86e709ce30222ffcaeb101e44544b986bb077617fc07c86f1283220241678b2c8bff1d245a240ad8bfe11441dd897315d61aec4078781015a03e43dd898919ce25d23ddcdc70de30d5456745ff860211463ed87d315d50c0690d8b9885f72e6c3ee8b8e85f304fc009801f0a5a0be417d894b0c0625cc57586c5101a21ac180845119520d5474383a7034203245218a17039e3c72228c4d308a10c064a589730d8a2bac40789c508a6324217dc2f90dce04fc009801f0602180c575880d10d60bec2ff8177000e068455d8e8714a517fe1808aeb101e203443583df0bfe3a1c373852d0e82134c78780071342114c5ff45ff95d6203c50284531a59) (ReplayFast.packedGroup 6 0x1afc54a432b80ce0bf4009801f0e5a341447b880f0f020d84496915d06550a9698082fc80cf004c4f3801f00260bf468288f700ce0e141e08d17101e0a944079115171a1f7c68943c1870a019c04f82fc854b0ba415283a70d890e1600f80131a0a05be47b880f0f0205ba033c067259502ee616954506c1019e0d2801f00260bf41c288f7101e445403382e901760f044f4895b039224b44c38073132d0f06174839f11ee203c3c080131ad62a6c6af8359278e340205dc39f11ee203c05d8d6b13ca256c398946d125a265a05dcd1515361cc4a36892d17ed019e00f801305fa0e1447b880f222a1e04406911106c2357c4968dd706b20cac06c80670782113c6e98185189a028c0e486f51e2e02ea227c01313cd0f064f38dd318910e1668389e3070a069454a43858a260e121afc5110efe1e043c4886b101e21a49bf94770a690bf600f801305fa34241af88f7101a44441e08cbf2a8a068454e43c183520d7a17ec35f00260bf430181a115310e0e47b880d0ffa193c35d933902760e0a1afc01313ce007c009835f1a0a23dc407878107174f3467f43858fba33ea1afc01306be069465e435f85fa004c68c860315310bf600f80131a090ade0258e10833f46cc18c40598efe01643c14161868e31e2067c7790c8e45443d183db02f21ba434b869f163a0e1c1328e69019d05160a2814314dd052e2708af90c3e2c740b1814b0acd019e5e38aee80b31fe40b98de88027019c0d0806700b2004c00f819f02c20adc2878533101a2064888875d2a8a28ec90d835514a613c40508a22856f0adc5cc8aad1a7a0e3424582d325910ade1d885090e5215448a68fdb0d2e16e4149416182ee3bcc0b0850f0a662034888954506aa288c79c84f107aa08820b0d35f155a34f460485130916226c1a5838b19360d540b0419f80b20adc2878533101a203c88891152a8a067c34842b780ce01641ef8013003e14b417e835f0e86457415b8b9886bf007c009805900ce0bf45cc82b707b2338c5f942fd8192350c55683910a260d2c9938c9b1a7a0f542b089330ca61a2436886cb22e623ea15bcd43089230220cfc50f0a662034888954507822afa0b0cb2b03e23172033c16100ce0164009801f131a27e42878533101a206488887fd0eba551490d896513422d0c418813b033d058602c816100ce004c00f82b711ee203c3c093cd1b8e2e4215bc2fd26ea2e646e380af0f0a1fac69e848b056e1ffa17ec6bf15590736166898a82c3019c02c83df0026007c296816105fa27e42878533101e206488a875d069619841c2835f039a24a21c2d21b13190bf60b083db10b2143c47b880f0f02371c5d5859519c61c420b0c2fd13f2143c299880d101e444488a954502c10bf635f82fd10f223da17ec6bf05fa205c51a435faa2e25fa0e6c52b028e19540798e91066e13ca033c0590026007c033835f0a1e0734245844f02f20f6c761838513423b0c1f7c50f0a66203c3c091e8870b0d5444d835106960e3c4e289b5044225ea0e6c35f0a1e14cc40691112a8a0f7c0e68abb02f20f6c1a8835506962cd4635822119510d7e9af835f18120edc16689f911de048c68f435f87be073469e4221875e0ba487686a4839b14b43948b1d0c3e13841d781af0dbe1e8c8c686970376052e2c4868e80cf0164009801f00ce052c0e6850f0a66203c3fb8781101a0f7c296874322ba08844d1835f180108866aa848b11360e3c50541cd9a7e27ec9af8c0b076e0b3447781231a41052e00f801300b2019c1c8814b0a1e4c9c299880d222255140e68533101e4454a5a85f324021a8c1a583550f521d8c2438a20839b143c299880f101a1fdc3c08391264e0d444d9835f18a5052e00f801300b2019c9af814b039a301c4cd848b14662fea0e6c0f509e64d7c11081cd0fae1e0488a8dad121627da0e6c3a706aa1efc4a38b2902a605340e6414b80ce4d7c110852d02960fbc17483a707be1d0c2b581dd070a1f5c88a86c51b5a27da1c2c7bf1a7908861c287d708a608845db88670eb6374c4cd44538f7e1dca033c067093a143c299880d22225514229809f19c60f541a58a7688a7114c1a889b6893b0bf404f80ab86a2317a033c50d07be14b425c935f00ce029e1a889b480cf143c299880f222a52d42fa87f70f022034371817306be4414a918dd30156029c08d84550f8a12745de850f0a66203c88a94b5240215ec1a587d307221b8c1db869d00cd14361ef852d17e612e604f81ae890f05e474b82a51d9d11861a58c2888a7143c299880f0fee1e04406835f1a61113e1ef92ca8783143c299880d222255143de43858f0244544918dad08a50bf655786bf13f5052e52686bf1335033e72f84f28133006400b80cf237d016602c8013003e02640a582fd070a06842878e750a650e161ed8b730342273c6e380af0f0a1e043f5880f19c6113a17ec01302960bf4543850f0a6620343fe8143070a20c435d912719890e164968bde85fb007c666814b834a004c04c8059003e052c17e81a90e5a143c299880f0f0214b44288385190a122c1e043858a5a050c396831f09a6407218fc39f25c6057a17ec1a900261aac2878533101e445440687fd05fa050c18f819f10610c7e496850f0a66203c88a831e85fb05842ca876c8297026402c80132602004c0a5872d073e0f3c00f852d09a6)))) (q (q (ReplayFast.packedGroup 6 0x1ee462c82ab22fe07ac16f833880330064669430b828645c2160c0d90d49070e0068ade82df2e840e182c102de12dc3968523113206a41d5856d22ba0c2c38188f10aa215862b08d0c8aa3270c1a68976896f0b0445c82c102de070c1e7872d0756149c9bd856d0e4619643818e810c5d0b06a25816f9b6a05ba13cc021002e53ba0b7c27900322a0c0e1869d09f205bc5ee8cc913a20f0c410878d0f0238ac6614279803232ec2fe801902de27442a883991b8e319c3c28bdd0f66028413c8b0682df149c00c81c305d20f541d581770a1205bc33280a123ba3884357945e82df330c1d58177256a0ba43738bdd058e05bc8b388b50b2a0b04730416f95062f741e182550a4e0f546648821096e1e4435d87b90e4e05bc32c87c328d605721c2c5050dce0e120e1c1c315fe017a0e1caff0032070c28286e713a20e160bb83b101962b7c293843f1dea11ba0e1c01903862bfc5ba41c380320e143a481c315fe196a0e1c01903861d2657f8c3283872bfc0bf8cbb0bfa15446e38c670f0a2f743d980a103862c1a32dc34718f50e165008275803206a466940199a922e8400c8275070a196a390c43f25ee13fc24f88c88cb7525432d89710fae1e049e6834b19191b7e07a85291d0649da1c2c3850a0a09d436f86e70e421d1e07a831c8e430f6c35a4385870a09d636f82751a1a1414390874581e623542948b43087e12140a9814d0186449427e917507fe38fa390c6df04ea3434282872107a603d429492d1087e12140a9814d01863a0c95e47218dbe14ac13a80191a1a05e4a5e83ab256a1c46373850502f23a8417483ab07a603d49688885090a053495592cf22ea478c18a46f181ee4bdc31b937f1a551b7e00c8d7a8dbb0eac46646d1887e1a92365c4c709fd1ad629486b48d8b354493a8c108d6b05e421f80f525a21aae70d84fe8d4b415c161d2f71d06105c161469f8d5a153227cc3ab0a461414373843f063a415c07680f1018600ac95e846f13b2014c30880550b2a2e7c45f87270df2537a18ec5230a0a1b9c21f927720ae0c7420b80c308e627643d78b9f093e13e4429469d8a4e03dca1f46918fce06ea335c7810fae25c2330cca31c6e34e21e0c6110c46159a161c0c3257900665d080190cc2068455a85090762068465089710faa444456f88210586003464b94511a750b0e28483b115be00341d881a1194225c43ea9111104221ac0658adf071a34ec1e0870f26fe514467086bb0c6e04ec06c84fd0586522c1048b27120e0d4c62c466184ea19840d08a968cc3006413a8d1107760e341ef85191ba20d2c44887d519122fc488888210efa340a00cc0191de10036065800c870b09d41a58c8880330e1433585f10762198433586d30a46032c28481770dce006495a8ea109fe127c34840198cd61b4c8b385230762198406583d50a1205dc3738019129a1a464ec88ca803305dc75085ef09fe099400c8b188cd70ee46e887870fa9198613a8d0c8cbf188c846465b8696270a328cd4d140109d66a48ba104ea04e4500838583422ad213ac3df289635245d08275070a0f7c3a083510772112c09c89710faa444441086510efa2802328c3d118b227d41d582e90ca10e161ef874107722e841c689710faa444441083c1081613641c2848921a90e16678838517d10f061e08c048ca305dc8ee88e484eb35244848ba1076205dc1a883b90bfa0b4c4b887d50fae44443d8882118ca4ad412a8275038234e48b388b51d9d13861d8850926ee46ea1e0cd3b070a34da195c729112a284a0b1c4e10e520cac0b186d1078114de078802a84f3368416886e7038614dc13c464f8df25012323c37b0fd117fe12e91c68beb1ebc393450b87aa462c99c850b0e4d0f6612c83d9075e008c08080ef0a9e44c4884894d1c26196c1058ea28b83077444e940c8b2b196445a87af0b032e7c2a6425b84b64db22b0cc67182115465ba80af13a106de1dc8f24836b06d40db87ca8a6f30cc12a83ab11e514d631d8dd485930eac164450d9da21212279c1cf225244842e088da89a30eec3bf87811df645ba25cc5671ac112763568292891753748cc868e84e702bc1398dc6890f097411744538ace1c9a183c30728c9113e1d786250b121c221c5c38f070b1464448436184b20f444504345839e08149ab824b020a16b41ab91288687421c7ce84592125033e1978e9480cf1e8c06786dc8027019c00984d1034a004c0338c8b15aa2a6205dc0670026007c05d81a1034a0e141a18f0718590d0e72489bf068a272a05dc06700262a6405d8347191502ee56a8c2080cf02ec0d0806681770d0c17e8013003e2a6468280bb0286144c2998d5f101a0ee43fe8cb71da6449a05dc0bb2222203447b432b8e5213843ac855b06550d0e0d4806682df0f543938e15068502eeaa28bd71041019e17e8013003e019c05d816f13ce341447b880f0f020e2c1b08cbc87831b2c2b3829323b10d8637483ab1c961cb474787a30bde1b442b3822f23b2164c767416f80ce004c00f836102de0e165f98cb886c30bf4009801f0a5a1cb426981331fea0d844d6812513c10d860908123188902ee033852d017606bc17e872d1bc102ee03382fd0026007c05d89e312b626b41a889cb0e5a24b48ae89968657193439040bb8026007c195836111ee203440791110f02374c05d43619972) (q (ReplayFast.packedGroup 6 0x18f414f80dc840f2b5c83041df8a0e070a006c5070019067e5f78f6e8297022c043802a82133fc40b68f78803304348f14007800e069400c91f28133031473340198212026400c80070296512c0e78179075e1b9c17483d31c9643b42a5822f040a36741ab92150495052e9cb81cf03420ebc0ef83db11a61de42a8856b21e21bfc3d78e5d05da067a04cc019000e0424a2581a102f20f4c110814b0e81001e00c8109013209cc10380072891081e1d781cf07d22cec26e83750d5a44a41038e1284e7006404c8007021251240d483af039e3b6c77b80c504e60bac09842739db6073c2a5827f0d5a1abc12e81bb040f04149a993568133001c04c8afa83bf4e5c0e783af229a1c0c3cc885b09c613ac35690ed0e4a1c8c2d981ba8133006408481df035e073c064890f01324dcc6c5812b11b2184c11791eb010a081a0efc1df035d081e103935683bf006408480c91db500e62c18038800f077c6da8ab5021200641d780070352378413982e905661abc37c873503da1b9c500832b03b64c0c1a28b2f18220b2c6a44345879235246a88d270ada048c69c8dff1ce63e92195c3c900320a3419581050efe08d48308b328657006414680a3020a3e4c11a8b2085670ba456c9459236604c45658e8b00424b62139c2e9068a09fc243854a800f1b9c011800701de39320efc1df035d052e30f814b1ff5077e084801903e247ca0a5c25d06ea187c75781cf018a23f476791b3045e081499e4109a922069463294870032524408483d90796096401180ef1c9a0ebc1b08d51129a077c105928f1569042625b801929220ebc1e481090e6a0fa2084d491034a31940a594910352304455a8d491aa22804084938082970064a48872d02960b82101c0f711920af2070c06307460382084d4ab10dd017e066880a80b3033445140199742006402c88152896006402c881519a6006408483ab00b24fec35185050c3a1b9c02f81a10406280469382731a71017e00c8059102a017c159810900320fb450042b385660eec00c8109075601649fd86a306562ad46938d3902462002195c01900b218741158a008567006408483ab00b220cc6a842739c56048c3fd42039c96235408080f32821065e88886471d26338410180d90186058e8d5802a815f20540d740599742042400c8059034a1cd46f081a9015e17f455a40af82120064057832b1aa102be084805900321cd40d48de1034a2ad4500856124b2198202cc05919a5019e394816300cd0166a25827306ce065c08483ab00321b9c0d08e4b1a1a28046e380af00b223540798e690566182c34540598f061fe43bf81091a4e048c0b986e50756006469c84d30a2a126c9ca80590f9a1a8c21e87030a524dc49738fa284e709cca25406787561de4195864d00cd0d9ea2581970a1200640d0817902120eac37382e907a6392c2a68c1101e6477412f836723e515361dd82c50ca23432284c0190e5235420cbc19719a50fb62848e610c2e0fb4366854c8a131abc35683ec88af21bc3c68e3c832f512c0d781970212006460888ed0527195c70b4197832e06bc00c81091b164dcc356829323e6083e28483ab040a173c125825109be083a0cbc0190212058c65092110fae1e042ca80190212058c65092110fae1ec40cb91f287db15bc20b8edd0c95065e0cb850902ee0b1412b810905d20e3400c86e707da398435786ad08ae023c2eb843b04a21a2426986430bda478222bc4d92106422484b84571a190fb61d591b484e7006408481631aa1071607593ae81bb095c1c983ed04e6338430081c501ba036c2ac45ad8a42113682b80c2821311340848b59068e2da2084c0190b5a20540d2865b0cb236d435289b114ca31a408485608d8b4964a2846a5868e196e2268ca28cb306a42d6c44d0b5a0d44226865a8b5b414c619444d80321134a48455181ea4b4200cc0191a910b0621f94f084eb03dc290872083db0ba4a8485db1b0e16b44a24149982a329c0f68b32803305240d2801882df0f5c0bc8529168610fc36586b482932e8455a80190aa205bc13a82c10cb206a46518a0124a21e343c9878110e638ac0a486f11a7119660d485fd994649443c687810b2b1584500455184ea0b0465192510f2621cc9c08c10896f328c1a38c6484eb006413a81a9058242c43bf8a011c56349a160c16f1aa109d600c827502de12dc0d485510ef61e042b682c1058e26747158bfc8adb08dc88786c485831414373856d1c5614645fe82c11a3515b628c899d13ea0b0621f82570c7614841608eac8aa300640d485508ac338ac6e38cfc8aa3158450044b7803209d417483c9074a05bc3738c15058e095c9e981a91406319c6888505096e1dfc7158d2a896f305488882a91042036469d92f70f860b0a13ac01902de09d425b8d510aa226c42b68c508aa335449c583a50aa214140f1938b026627b43db8977164215b671590b10efd15469c590b10efe0d4c58b8dc712ed12de2a88505003209d40b78d51096e04cc739859518a226c4091856c8b2b27b42b6c43f0586036407680f10202040c670802b08de1e4c1ff887309b24dfc7f48675279d154600c827505c215b409985508adb311c5dc8c671361154668689ed0aa20b1c60845518bfa3f8437c94c51a4a280225bc3c70dca0f240ba8c11058e095c31d938122e221bc438813b0286) (ReplayFast.packedGroup 6 0x1484289852d1b8214cca6880d9101e04ec97b840b222a1e5426c83270a262b5415587dd11c62d942fd8c8e8557260c65482ab13790cae00f81a90a4222641e1852d1b82534406c813b25ee102c3ca84d902ca0c9e0668eb3216505962898533101e1e0456a8c9316de38ac4e340f186be447a02cc06702c600dc00f8059102a06a49808ac1157e259428887dd1545016655d805901e22afc5518a33091a204a078c1a912c903268d18ac080b3007c28280c901e2016451c40f18192007c28288bb0dce148421f82e520ae03c406192bd0c52468c51f40c9803e141445d81a91576095c00f85050dce14b41638521087e0b9482b80d901e203b4061802b22ea014c1ff84d90192144488d40c992d22a9c5498123091a3fa2033c0670025025e3eb84572311019e04b83270192058c19580671a860e441e18dc11d56036474d8d4480cf019c30e81651e9a0b02195c0971999077e283822b0196447204bc03703bd01a621f85210dce0eac033861d0a0a5234a7893fb02ca415c02786ad10be01a404b802a864f00dc0ef8aac863b0eac033861d291a0b0441993fb02ca08ac06680c72a92206c0478a1106390c7e1d5883283bf077c965431da34e38bc41f41df8752077a184c5fb073614d2181c0cd0519036e1e1851329a23704299806101b6203c88a87df11010b9629086e70a0a0c7436840c9806e058c06492ca81ab033475740c987520b94064801301a22b7c12d8907081e0352172c30305ca33341e18513063e2e5c1628308863f0f0c28982cd0613469c1c68b9886072ab4172c3a903be007a171c2e3059a0b1451c42e3950a0b1c51742ad874e292c29942ab839212348af42a59ba22d2210ac8150549058e0b18bbc8387141c1d881c2841f17dc18141cd8be608aa0cbc3c7032d058e01b81cd02c508366e490df1b81073652981cd1836144c56a853317a20d9440641cd802606a44d08a530a260e7c2968ad50a6607345e8880f0f4e30620e6c39f0a0a1cb445d8707063e134c80e814302822f2c1e08e8a81c7038c5654163806e004c5ef816305c60ea40658adf0a0e294c2898c190a664fb4407835501b244545728107296a02142f992bf120d058e0b18bdf00be0b8c1d5883327f61874282817701962b7c6f9847302560c2426f844308820ab48df814b211a0f7410785cd041a40c4572416382c62f7c52982ab06aa3efc0f88ae482c7058c296874317be294c0e68c1718362d2460c82d31b5107361dc85130a662b546af88190eba07343d68c0882c7004c28280590a5a06bc2968505042a1b7430883ab0e821c141178adf17be36540b18a52832b0b4c35c41638a2604ac06880cb0a66144c4068819222221ac3ae91032a8a239c0ca813b039a03640b186bb0daa1c3c6064163a6720cfc1ba820d02c508565ef821514a50b8e52982ab8d7e268210ac3b90a2614cc6af881905561d7410a42ab901a2064888875d11ce440c44981cc842b301c6e88b44839b2f3c6e88b3e80cf0eac8c94037834a019c01b8bde80cf06940338037186d02960b6816b1fad027e7a581691e89019e03381a1034a0f6c296801301ea027c2a89237014a07341f58743042a0aaa052c3db01490b765f28532858714b499742b389364a22156c4fb280103863c0911501c234d413fce2b175d03861ce87dd0dea2e542fd8d2e80cf0bf401b873f078a183431b8ec6806f019c01b80e100ce00dc07a827f176e23dc8a391f484ff23545d842738c6e1832070c1a1131d02ee39480e0806f019c01b80ba81c31e8c282884f0c3a1a5c35b87010d1d00de0d08067136a00dc070874726ea0e3c282852b07b61ba40bc843f0aa20acc955855681c3038401b806701ea3a6c13f827302fe0edc15682cd0f7e23bc3ed8ddd03a50ab662d91b118a509ce1db8c5f18da143c139427f881622140bf83b708c2130c16687bf11de1f6c4ed87d3064d00de01b80e180ce1af201bc2fd076e00dc1c7806701ea14a493b86371d8e318447b9147210100de01b85050dce149407a843f20ae105c16180c3291900de2928067031a03d420592770c6e00dc13f80cd00e21b7c8fd80e108e101c606686212a3601c213fcb5516be2d8428887dc80cf004c0d080671342019c13f83ef181109fe033827f07b60f7c29680a58e8e02941f5427f81ea4fa44428637076a3b1c16e41cd8a0a0eac29583db0dd205e407a92770d6a22d495a85570e2102961ed855108161f1a033c0a5002609fc02f801304fe0684a808067076e0ab415981cd1e0227e2159c3b705660b3447783e30fb61f4c09188f71a3d0ace1ef81f31e0234f2156c4f904ff027c1ed83df0a5a1d0c3d1827f01ea154410a84d305573f3483d8299299509fe0d0888712d60edc8f682cd11de048c70341cd858a0732052c013014a03341d380f50a5249dc2da8fa9019a1884238802701c3472408340a58342029400980f527d2263431b83b724361f5443584d7141900de1db82c504ae486c47787d50fae1ed408d87812406548c049803701c102961db80f5014a2eb40098ec70c6e4fa2052c3b7031a0b1412b921b11de1f543eb87b50f02548c01b80a50236038431b93e90025038615582ad03660382139c2cd1c5d0886310925c81bb146437283c304ae0e4c6e3877f222221ac3e5945119c20b7c17282e302760cf435d87130c7e))) (q (ReplayFast.packedGroup 6 0x180c641419b803e4b2a0aad1131ba101de03b8012812b4e940c0407780ee0bd402c80eb003e14b40aa819b035e0ea40658adf120e0824077852d0af213641618fab1f9a41ec04a820901de0af407c80850b6641f204ac0930bc243ac2d182250129066e1e88d9a82ab01dc0cd852d003e0bd402c80eb02aa06bc1d48adf120e03bc0658579299608040778d84840314b426c85e121d60d2411d8ad515f9066e17a805901d614b400f8155035e0ea456f8417120d055617a805900ee0aca075c25f01d6110c05f917880ef0bd402c869d0336007c17a80590a5a1d0439d839f079606a428280f700ee09d41de847703fa03e499e9255068a46cc9aa407781ee055428286db00ee08042b285690441080610188c904021a4203bd14900ed09d6174839f28be1ab413a86d704162b2c18d945c84eb0ba41cf852e844308bc17693ff17a9066e17a80590d3a066a109c5fb0ec1066e296832905ea016439d850502aa09d40bd8417031b030c04641558ab6157432f4077857a0ae4331865d06f601da07dc521087e03ea0a7c2e911e60004189411387763b1a07ed471101d029607983d727de05540a783630186088204fc0a5013d03961bd836d28b101de3278adc803f004c00f82f522c60162018c399223d007e17a805901fa0bd402c80770062007c70e8752803f004c1b2801f096614b426982f500b200c45a1819b1e2605e4283843f0d5500c617a805916860bd402c807706ca03948ae803081cb07f43d58153029a097c1a2802a80630d9400f84b30a5a134c17a805900ee0f5c72e91b31fea044c1b69337057e14b42698fcd042e063414a912501ca107404792131efe1d9c018854882270d9400f84b30a5a134c78982f500b20f5c0898179070e004c1b2801f096614b426986db21e63f34a6582f500b201dc10b818d0c1a0ac471a907a80ef068417a805901e60bd402c8b4300260d9c17a805907ae0d8418e836d057201dc109814d0186088408388ff289e1dc40228323062d0c761b38365003e12cc17a805906c20f5c0bc852d09a60c7478982e902a6053447980c304be041c47f944f0ee20114191831886cf007c25982f500b20f5c37383ab16860d9c0898de706390d9e5a183ab0dce0f5c0bc82e902a623cc0a683bd23ba097c3e042ad8dce0ab21b2c01305ea016429681a528821d021a2c1d528ae236a194c6e90dce1cea18ece5d28ba044e1bd8112803f069400f42b3873e51b200fc01305ea01648b1801e83f70eac30e93fb0d5e1ab419487e7057a1a242d8822e803f004c159831d003e0bd402c8361068a14b43a18365018e02fc71f86db299607ec87943658a5a1d0c22580f3031a05e414a8fcd1f563c4c86a8b43033601e4306816f01ca44942728775251610748a587ed09220d9487784710cee10a487543659e260fe46b490c120aa43aa1b0c0f307ae05e412c83a71d76033474288dc868b0acc00f92c4864710e431641fb9bb6380c1698b98803f14b43a182f500b203cc1eb818d052a007c9f788d502aa053c061822106c613046c484cb22923f347d590f320f60c8c04980630b52485c0fd432784b20e9c9ed431d85660bd402c852d12510ace00986e705ea0164156c50502df1d140b7422184be46aa064cdb11e91016602c822102c600dc06442ab8dd2149c94940c9925a032415683c915460e0c56040c9a6020aac0648aba855b23dc406886b0dee2b02155c2ab03522a8c8d889648557004c45c8abe84430aac02c8163006e088214bc3a915bd0886496831d08a2004c28788f7101e20643c087f70eba0d541938221052e2a94156895c852f0e9c9e6894f06960a5c4ab42218c4208847548a1b02320acc989432788a2486c51d431d925a004c22883b709660c72155c05902c600dc155832708a224b41d388f7101e20643fb875d06aa0d145508a2106960a5c654434586aa0e9c3df834b154a289414b8a76864f0c9c155432b950a468c54542fb945e29fc7158958855700dc02c816305560164496816285c71e3c3ab84b485570b8c2878a8714760edc7134067a0ce203202cc163006e019c02c82ab05f60cac10a9301068a004c1e185130a6620344078781222a0d846db88e3014617cc6a2911720cd0d86a68813b1a8e2b54a7a880319390d1602c82fb13f10cae4af8215155e2144aa487dd153d0bee0d480668557058c01b806700b20bec1938aad0a260aac69f81a912310aae1938aad0a260e7c00981a905560cac29991a310f6203a195d1a313f90aae1e182ab1b82534406c813b0a2614cc40783cf073e20f41f48ad5087e149c64e84850e2a3a2a193c05f00250bee01b816300ce0164556851300260aac19382fb0a260cac48b8d3e8657144c299880f0f0244540e487ce864f141428983270a662b544068c9907920ba445690611a890c9e28288ad23463512155c1a913f1038688a88c080b3016403380e10352058c1e18851003e205429085130a665344406813b0816419c03885130a66203c3c08ad504fe0e7c1f387dd1aca22ac64a427f9a6a09fc50740e182c6038400f82ab1d1a036497b840b0c6e47ec20a8e831462199c2f786ef0a5a2b5400784d90e76176487790d51e1e43ac1148677195503861cf82ab003e06a42898e8d01b20b9497b8637082a14cc518880f141e03840668fa885570f0c195801f0352) (q (ReplayFast.packedGroup 6 0x300a1a4c16317c2136c5ec4323824203f212fc01f04bd09a656a8c1e84bf097c191806904d20d2c62e925b184d0d1681784cc84bf09a412f8c3686470c8c1348059006e29a41348163068a01641a4825f0a5a1d0c63586bf00260edc13482cd069626d40658507045627642f9856b161e30a21a4c34500b21afc0098269070a26d21a2c26904be016461b418b93aa136c4e640b7875a062c12c9133016d0ca647b849b095d09a61a88329002609a412f89d3072a39240908ccd04be03f43a38a86865309a4009850502ee0ec40658adf00260bd48ba94bb055509a6194825f04d10ca61a884db198a097e12f83238d3a004a12fc25f1172004a12fc0590352097c01b89b518e229a462a85130fb9097e191825f03520c9e26d89f08647097c0d2949b072e048407e8aa284bf097c0d28dd30f02203c34a8abe863f16c419f431d8f0236fa035c06b02b90c1e28286e7291a10fc20b85ac860303dc44442fb868e3202176c36b29f509fe8ea81b5824204944e6419b86a200da060c675104502ee0668629075e44c2034c50f00d2030400f827f01760bb4299880f222a066c0d481b514b6357c1ac8fbd0de506d603480c10a1e0bb4299880f222a2034888801f072255140da8a608337066c03480c10a1e0bb4299880f222a09fc05d801f05f6357c496835902c61bcc37a86550be61a2c3988fbc85f74c0452d42ed84fe02ec034801f18e10b0e3ee8c568577255415cc7dd14c109fe034801f18e601a4060801f0c0629a20cdc0690182007c4da86bf14d10306009819b00d3004c13f80cb00d20e5c2878533101e445437a85f3101a444415d81a10352112c1a88a87125a03045ef427f857601a41cb850f1c9214cc40791150dea17cc15c827f0e621a2c32a8965125a268215dc069072e004c2878533101e445437a85f30456143c299880d2222392415c8965046e283213dce4904f6392430189648573069413fc0691c9237f41a889cc83f718d42698fd28177004c40a80bb03f509ee1a889d680d33924034821504bf06a4505406984be01a4134427586a2337a134c35119b501a6009861d1bde39841f886a300d209a2137c351198d09a61a88cc484bf39241a889d283f7004c29681fb035d096e05c853683db0e7c0f6425786f60c1a110c043289d02ee18f80ba841f157c2c040bd818a0c9a02cc2f500b102e605e825a816f3c0c09940038172000c05b42039c1e0012094c395025203f2100c201287609bc7ca4201a0b6218484b40fd8a2603f429941ff8faa37420fdc3b1106506d678886f282174dfc31b82ba81533a0c0734031901a4444a28880f0f020e64018952f0152042c888817500131b941e381b5001107860f08b5b05aa2b1a0f0c2d30d91066e8b1803682cb095c0b9827a828f279c404898c827b337c0f08cd081df331c9dc8cd081d7144c29988a5071a144c29986b91ab60b4c65440c18caa32f430791170d1211c40a3858b0ace2e7c53d4009a8a2002467040b1a222514203bc30d016101a647b849b255d007e03482f500b2004c0668373074e0964144800111e601cc00f807722522b541aa8afc80ef2b5463f401f80260bd402c801f00d201cc1d38259019a0dcc8948289000223cc1a44069802601dc17a805901d605d428980690d7e0ee407786e3072214cc56a93ed1abe5344407835501b204ec88a87e1296a480409f813d052e03044838de5195e2bf432a81fe827f15ec4b98ec70b4a1a4c2f28854827b271409f887512f503be07580690d7e01dc17a805901de059414b86bf02ca2b549f680d90182241c1dc94d102764fb406c8de502790596505831f141904fe4e28a0d095627e2077c2f500b201dc075806901de0a5c1dc8ad512e64fb4a6886bb01b204ec0608907027e04f60fd8cac81df0ee435f8ad512e6534435d813b26322712034c16500ee0bd402c80691a3a3372034c0eb0a2601a4299880f222a20348888ad502ea059422580770cd20bd402c83c70c063b1ca7a945119c21aec2d2813b027a036407782970182241c09f8b63121a31dc1cd94ff041e093a077c6bb05ea4c64077406982ca01dc0348cdd063e336a034c0eb15aa01a2077d1150f022d8c4dd825f1b6e09a4471406981d6059403b80ef052e04ac06883c70e160bd402c94d11b8253d409d80d90d760304015813f040201a4640413f87a208247db40eb80ee0bd402c8d1d003e2b040758165003e0bd402c8a87147636a44b9834b059e1aec09f8a7481df05940cd40eb81de007c03b82f500b203ac68e8ac281d7080c14b807705ea03ac02c40ef8a22007c0b28203052e046403b82f500b214cc0778a89147a0eec4b9838d234e1aec1a582cf079a29da077c80f0fee0ea49fd8aa30d4612c41f88dee81d703ac0fd80ef120d080e101801f158201dc17a8d1d00b1080e0b2801f0a2214cc407878105f625949e68aa282cb06a4101816500ee0bd4110805884bf169488a884d0d264454371839d11c621343f087cb0af6179418042218a2614cc407880d073e08841748851216235ac50642218a262b5411087dd1921088656a89c48407059403b82f500b20f2c00f8ce312ca2a8c30487dc82cb06a403b8851040601dc40a82f500b205942898533101a203c858878104fd05961018077102a0592101c077102a007c55f40f1873a03c2100cad518f2) (ReplayFast.packedGroup 6 0x48407e8095034a055c1a88058815f02b40098505001a0e5412f8dd302421e0407e880f0a6602bc0ab8ac0815f004c12f87452a9102b612f8037141902ae12f827480cf02bc01bc0e10352019c00f80eb006e481c0558069034202b41dd8aeb101e0d2c88a80db049e4804482813e81b7038400f806701d600dc0d080ad0696144453580db185102b600f806701c2003412f8b6118ea29b475883b927da534416780ef01b204eca448af6815706a400f806701d600dc90380e1001a02ac28883bb12e63b1c8d386bb0c6e0d2c0f08ec5169a30944318c28815700dc0708067003e06840564037803e03ac12f82fd0196141c00681a1006e02ac1e885f301de0384033801f15d6203c88a94b514d62b5461440ef81c2007c12f8f9881d7097c17e80cb00ce007c006852d0176138407580690c3a04d4269820116ad03ae12f82fd0342003405d80e100ce007c05680ef01c20e341dd851100ce007c00680eb234e0b4c53340ef84be0bf40d0800d0176019c00f8a2b0c06070c5ab40ad84be29b46378b61015a0652070c1a900ce007c0778c3904be30ec17e800d01ea481c07040f58352097c17e8507034200dc52d83d104d103be00f81a900ce097c17e81a114b630ec30181c31861036e367800c816f10fc934409584be0d82033c351035202541cb8067049e17cc12f822b05f902ae1d69130812b025405b82fb04be0bf400f83b127f602ac12f82fd026a058205bc0b7001a097c17e809500d20c0466740ab8d4602ac66240b7812a019c03481a104be0bf430e83b1003e3f2c09a8adf230e2a0417780b6812b036c04a825f05fa05840e182fa81b7068404a825f05fa036c54481c31501036e00f825f05fa14b43a08067078e036c10681fa81b7019c12f852d0e820bf400f8d8b26e643f49d3862303760bc405bc00d07a2144476b8532812b068416b80678352019c26d825f198d019e12f82fd0a0e06a40658cdf121e068408c939d038645d41f88533255a03ba02cc25f198e04f461d403790fa000405b400d801a069404a825f05fa019c02c800d006e036c183818a812b01a4033c00d034a019c02c825f05fa0034294803702f2058c07a86df012a062e1a88348812b097c17e843f0dce141427f8499012a0b045fd8bdb13360fc4775416380b2003401b8e4906a2264a057c80f0f02374c1a8818a80b3097c17e8059078a1444006860d0c6e29f202cc00d034a003401b80af00b102ae092832880b300340d2825f05fa003401b817900b2019c0558dd302421e0c3fc835119be331c66886e70a0a149418386df127502ae12f82fd001a27f450780f5012b0c1c17240678342003202cc25f001a00dc72481a10336275a006c25f001a01640b18a570a22019c094895280cf003402c816303520d44522405980ce14440068059012a02ac15d84db154502ae00981a90156296c1c880e1839a093a055c1a909b60d4453f409580ce14440068059002602ac07081bd14d6298409191a3012a155453341bd8a2204a69d28dd281c325541a891a312b20d8c4b140ab80ce003402c8013035203845358a5b2346299c09a80aa81c3004c0d480e103860d4454440e181c20d4454040e184be01a41a8832a80cf003412f8ac0801b0034033801302c6136c1cb88c10f0244546e986f5039a2662033c00d02c608540068067078e357c00980e1041a266a070c163002606a407081c306a22f82070c16301b70d445ed4067801a058c12f8359001a097c0b1801300be2d2c1c9806706462692033c25f02c606a41a88be2801b016400680670a261f7462a839d0645019e06d800d00b204a43018513002603841938067135d038600986ef035208ac79085f301c2481c12740e1872e0382094c00d01b601640de8129234626ca094c1a902520e448d18c34837b136c1cb89f10253004c11585f301c3038437a40db801a036c28987dd04be34ca06dc0db001a0f0c02c825f037a004c12f81a91e4208ac2f980af18762d841628b0e81b7003409485130fba097c49b80db1a5d04a600683c300b2097c09481bd9372136c4f94129802606a411585f3015e097c61d845f18dd02be12f84db04dd003600681bd025206fc02c80690026144c057821500ce317a10ac395064506fe02c892d037e23043c08dd3234631b20dfc01300b208540e98367072a03f2094c1bd00b20d94034825f037e04a4183801286cb0164496825f037e0d94094cc75025234d20dfc25f18c204a469141bd801a06f41c181be815f004c29680ae8707004c03485130706019c4fd4383802601a418389f8837f06f400683c30c0606fc1b291a3140d0d96009821585ca036474641bf8cfe27da0dec00d04be283c02c825f13720f0c009892d1b820d444fe80d913ae08541724135819618746f783b1121e4fec09a8053274e43f40df81bd1d690036006836500b20e0c0558013060e3c8429090670faa486c1a88b5e815701a400980cb00b25234055438380d2004c06581a911a2523466743658a260164009860306ca0e0c1a88385038631b21c2ce871dce21ca1c1c35106cf468c62d43658352180c00983650386468c66b4365a346332a006c059125a004c065825f06ca0d44630800d18e90d9600980cb0352097c66f8cd1001b00344874363842a259a1b0cac309b62a9a033c5330a42019a1accc1d09b6))))) (q (q (q (ReplayFast.packedGroup 6 0x27ba154c50310ed070e1119172825304a40e182cd068904a616382d30251095685594c92149065e0d38197042b0f7c01441f1834a00a20cbc1a5042905de0ed90a882b306ac4ca4153800e07320a6c58f062504ae28092b681d33fe40b4901e819f0dfc000831080530d841b2820d06a207840a9820d06a207841b0802906ca06fc06787e5024e06fc003820d24361f5c3c083b4819f0834003832705d205dc8e083a90342093c09592b504aa033c0a68126819f0ba432a81fd1ac603e425580cf057a03a4a06414d87aa486c22482c50faa0c7445882a882570ba48e08007064e083407a8875024e486c22487d5063a065c09582968053047c106835103c20d841b28007064e1d0c0a68153037e00a472b824e82a7001c19382e90a960e9c0e781f10d464b6c2dd81788053047c1a881e105a63d1c0a9812701f23da484e808f0051054e0038327076e218a0a6c20d06a20784003836505d20d840b6816b029a358c1d88126829b001c193811f029a093c72b83c1037e09d40a88159078905360038327023e054c0a683c5037e17ec30381a102f10f160038327044607c427981788783001c19385170772395c4be81bf03e205e21dec5d704a10eee0038742876b0c9c0bc8d6705750ec610687431b4a047a1d6c6e1211619d433e90f4874b047413782211e1609a209ac1350bf204f21d1c40d0bb50dae1b592f887370334238927306050e66066862108e10e1e2108386872f145c0a18934801300244f6414980120522003c009000d0e4e0048ec8870f002424b43858012325a170c00905c10e0e00494c086cf00245c443658012512a1b1c009277d0d8600491f286bf00249e9435b8012244a1acc00911c10d260048942868b00245a3432b8012304a194c009127d0c9e0048d4e86470024687431d80123432183c00909290c060048bcc85fb00244e142fb8012308a178c00919110b960048c7a85bb002465142d780123292161c009194d0b060048c8c8577002469342b9801234a2156c009155109ee00489f484eb002469c4273801234ea137c00912c109a60048a9684bf0024538424f80122ad2110c009156508560048cb2841b002466941fb801231420f1c009186507860048c6483a700245b441cd80122e8a0e4c009146d070e0048b74837f00245d041bd801223120ddc00915e1067e0048ae28337002450f419580122cc20c5c009136105e60048a0082df00245994163801225da0b0c009165d055e0048492827f0024247413d80122fc209ac009181d04a60048bdc824f0024608411f8012352208ec009156d046e0048ab88227002468840fd8012354a07ac0091aa103ce0048c1481e300245d240ef801233ba075c5e3227103860998e7309a9036e36983448183468402989408177161c14e40af8dd61bb40dd40ad86d24bea055c47b0c85029601a85770b3902560048aa9157249d45274069a2563742033c8171b72306202cc0cd1b6500de0cf80372196108485c4037884a549a018d033157d007e28e84fe802739bc252400d8d321292004c01f001a004c004830100b2019c01b851100621f740048069189d00de0068013001201a402c825f06023182018c00d00260024018881500d201641808c5e8063004c006806701c203cc018839d006e025405280c7020e08842f9824e812b019c01b851100621f74004806900b2313a01bc00d01c20024034805904be318404a8c3a80630024006801301c203cc02c8031014a055c0638107044218742308c38806301a462e40098012069403380370a2200c41ce82dd0012004c02c860d0c6e044c61740378012069402c806700620034004825f187600dc630809582ae3e6201bc25f2362315a018c009034a00c4004801300b200dc61c8273022500de0048013055a0032018c00d0012004c02c825f055a31d2004c06700b202ac288800900620ae4535403180b20024533803100ce016401b852d081629840998a5d0246123491b8fe88063019c02c800d002602ec515839914c623dc4078781278e2982004c0ab0a2202540338059001a00c43ee947b18a6019c28887dd073a05cc02c800d052a03c41af811f023636dc004885d03922d52018c0ab11a2019c05586030a22004c02c800d052a317c05d8b57006214ca055c06700b2097c53685130586019c12f8059001a004c63a80bb16c20e6407e812318ad02560338059012a144405680ab14ce296c44680c1022502b602c8067012a1444009800d0156299c52d8a6b077602ec51582d31c5d02ae033801300b21afc1e38603041a30c204ac25f18761afc536406780b200dc4da405980b2144409480ac80b3019c02c80af0156069404a40ab8156136c1a3825f192902be03380590026003412f86e70a0a0d1c0b78a7880cf019c056851302ea003414a839501fa14cc093811d101a203c004831c815b016401b83471389019e02c8215006e097c1a389c880b30164288812900cd0026888800880cf02b403380af034a00dc1ad8966815f01643d0800c80cf02b402c851100ce14ca056c0db015e036c0068013102a0e9405680370266141405d80592716078c468898903a627dc3db897481b702b400680e102ae036a070c0372595036e01b89f8815b01640568603015f069401b8964815b004c282800d0e8a00dc12f827a80b302bc0568395001a) (ReplayFast.packedGroup 6 0x32d41c7802317da2244679922919ee01c46728781222a06ec6db84552969008e0ac8cb5034603dc67b80231491068e0858cf9032e2a4407781ab13be075c42183a70345075e437878d26fe1c3c67094510c6e0364192916107a2321a0ddc0ef0356277c9148cf7021633e40cb8a910a3205d40ac8cb50dca1e0488a87c5220a48042538ce883474a6c6204159835a03ba085c0ef0346277c0ac872b021505660d1815913bd068e0d580ee82b303bc0d68cb502b2042e0858cf682b30f7c0778159170607d4727415987be03bc0ac8cf3125e393a0acc0ef03ae05646728c670481056607781bb0356277c26a810b11ea33da085c0ef021605646cc410b9706042c67981a3102e33920d1c0ef03761354474410b81de065c548810b0441056607781ad196a077c67981a3037633ac0ac839b1c6e17cc89b41df81de06b448a872f17da077c3c08d6719d1077e3c689ff045233aa0d1ccb50772339440b8b830dde05fc2fc81df187a068c58a82cd01462fb427986c1271d09068ae8bec837703bc0dd8221835a32d20ddc3df01de065c54881bb1706082c67c822119ee1cac114c7ad1c9d08861058cf9077203bc4318cf311d21cbc25f41bb99d203bc0d5839b13be17cc31481230375082e1dc80ef071a082c58a82cf1b45082e077844b0415086609193eb278d082e1ef8ce506a2393c620887517da223c90d41fb89ca13b20f2c1a7000d002600481fb0315075e0d589de82b3321c0cb815882170ee41c881d702160f8a0ebce570fae1e0488a8db71b5a238c05184e916f9042e72b82d515920b345a081d710de0d2c6438159021617c45c241d79cae0e443c091152536447c6db8dad11c621345a8811901462df42f986a3062e07540eb83b282b32a4400781e504161efc6e8835102b22e0c0d58e5b1355082e3ea91112a8a06ac4ee41e58772218c1a881e50f1a1f5caa2860516fe30fc44f8b1083cb0e443c0911f06aa04641dc835110c62e0c9168aed0f021bbc41281e4841319f487c41e582fe276c6b28c42834733dc3b089de81c70ba41e480e2826b04d41954185873e4b6a0aec6930bca1b0c56d40fb86120fb2069c733117900c61c981ad00620e4c069815d034626d2018c0d3072600c407d81e481a7034c0d6839281a70e4c0d580d3136905761c980fb034e00c207dcfbd18aa0e4c9e6877f105a03ec0ae8915216231ca07dcc7118aa3ef41c8839301f6069c01880d3122a31cc7168f2281f731c47de8393177a03ec63582cd076e1efc61e820881f73ef462a8393034e00c45de8c7101f605cc1c8892f18e6134422b8d6f0a32166c6b2818511c6312c25384551b8508264808c4a82bb0e4c0ae81e5835626d20aecbbd1f7a2d741628c5501f72ef41db8c7102463c62069cc551f7a4f343c488690f021f5c3bf9111024631c41c98c6b06aa1efc78587df0c0e0d2c0ae8bbd18962d742f98c271cd6034c49280fb1afa55140d38a6881f70e4c28080fa838b31ac6aa86a91a5906ee3038cf682bb057459b4077835a01da0ced0a30ce242b2050c1bf0bf6047a03bc0770142053e0a7835302c102860d2824f01424e2c07a4199a13e19b485041958a06001a0b1c19d278208640cc415d96461aa457a414f83760d4c0f040b38d4210640ae401f8a0210fc00f4077873e06a46f081ad000e065408c81c5128a3a2c07c80770562053c35193030166058c11a8045236501de0e28945041601dc74541c5835a378403981c5066e08840df414f84120ba41898ac5029d07160ca81ad000e06946f082e9073e01cc1e8933d038a08a438a824124fe36bc18d83130e761c5434286d704a2157c0f2424187a2373a114c2e9034a065403b81c58b661b54a1791fc832b0e7c0ca81ad000e51d20cac39f25b6033c4a28e8b0412082c7948229056201de0d6800705d250bc1cf807300ee033c96d831528ea3ca44a28ec50452090479882af020d01de0d6800705d250bc0d281a9073e0f440e2811923fa40bca31945900a2011404686a3099625147628163046a542408380af055e01da0b1c1951e66058a110c1ad000e0ba40d4839f1d16117c110947502f204643038f330be61a8c189945906f108861748d631d1606b400381a503520e7c13a819b044209bc2fd8da10c0e0464a068e950e7509d61748d63035a001c03983d10e761e5413a8007073e050c08f816105a217ec711900d23ba510a22fc1ad08a7001c19342b98ef61e0471582b888a351cc15c42e5a3325432075c5e301d6100401b427f8b4e49e20dac27f036a26a2092cc6b0242049216dc40129ba0b6a0a3c1471415078e0f1834705c907ee09181fa85f70d441a582fa88871b9437180fc833b0674836443d8c461c3221cc0cd020e4c4c215839a87df08340d589d286ff0dfc53f8c2f05ee33021edc3db06aa2cd21edc3db16110fb631d938122e243fc445886e87d70d54511438b86aa25ec1c58b3886cb0d9465e43e7a03e3e040b38ff887b70d5466a43d98e32430a1ebc62707fa48121b2c5f9106d077e1c8836481a303440ef43d387522c2a1e6c3d508a50cce20b840f09a90c6642283190b220cca1e2c143139d0f0697a927a876b0d541a68c7e8763190c54643a986aa0d2c57e437f97b20f0c53f43659a9618121b0c3af0c263e5a1a2d5450f1e1d5c0a18517093612d2092cc6b024a)) (q (ReplayFast.packedGroup 6 0x4360d081ab055903ae5568d3d199a2e646a28f2f13f22e6409c8d0481930e7437185c90fbd02a6054824f01ea146416e83bf03c102a617e834703150276280847280ab01542cc8409000201546ae9273013a16648e48107084e01ec1f080c308d602a4064847f24d503260888115010902a605580a8813b03dc04e40ab875a422c0558198817b1a7c21e409d8002166402a83e11aba49cc422809d017a109c8e4807b05ce03b40158111010902f621391c90a02119c2418689023e0eb401b409d8ed2211400080551aba49cc213859923920f8405e809d019204542418275003e119c344811f075a4f3a064c05500f6225a062c4c709920fe204ec0550b3200040868e25013a39fc182813703d102f615a83310ed102ae84586710cee429a054c6891b7a047a042c22f0191017e29f80aa80bb16bc02bc0ab083500e604480850055008600d8021012100dea898f648067542c7b7401d806e10ec011400d8dce0654019801b018a005c0468039003a022408380070a3a074414686f9001a151201cc0070066031400e83af032a1c142a1805700a6022402f81a703a20a3478e82db08160c6c896841d06d60c640d681ab245200e409281b5059a43da01ccf431f1a3fcc7ea8fdd00ba00e202bc0070066031400e83af03a20a2404481ab00ae3b3c099401d803a001c0d687d90066005c1d780a9277a001c06281ad2452076c144836b02b20f041ab401d80660314075810700be001c00b808d035a06543ec81db017a0dac1b0840d003903ae0198007035a46943ec400d85ce02ac00640bd875e1b9c16d8023002e006c01b82e701562a32054c0c5017a44c412c947f0f49021e2448022806702a4206840b000e147410c88f5032a1514075825b020e02a404780b90296021c20e81a706e606b491483af0dce095c384862504e2384c1d184ff08320bcc36d84790eaa0844111841905e606ac3cd83d907b60a1c019823b022d00ce0ce9091201200cc831419d8ce206748348033201d0a1e87390cb0cea425212bc373075e1b9c37c828d015a095c2cb93210d5a39e210cc0eb04b6041c21780a9800e06ac075825b015246cc05c8107059e021401582190a3a0abc0ca8545034e06b476d882d1ce60a1a054c0b901d6096c08382cf010a00ac003851d032a0abc2a288f5035a06ac91483af1db604cc158882d0e121d540549208859f03ac12d921d020d0866075825b020e01bc003851d01d6065412d8107055e08642a28edb012109c6138806f094600aa10cc0070a3a0abc47a81950a8a03ac12d8107035a48a41d782b10e12189410c80a904e2039c331849f0681086600380eb04b606ac099810700fa069c0d680b90fb220b4042875500564824739813b059e0e541a8821906fd0b3e62a8c5d14d20d1461b42b18df20a3405685971cb21adc793882c855f06541d7800701d6096c2a1914d0c4a041c1b980b903561b9c26a8643056204cc15742b1832a001c26a83af0a86453430984150eb10abe0378479059e00aa138c0a91192039a12dc103000e096c075837304e206541d786e7055e0b9c25084a3056210ec20685431c264532158c02309aa00da157c5af01d645cc12d8373032a0ebc373904d09460b9a143c9f113f20fbc1a28964850734b40918a0484eb0454173422f82d205ac7a1422384960c4c3ec411794462b941c58b0a821f139c99840eb822e001c0ca83af01d645347668271245204142a1810f081a10ec8c78223045e073c2228ee51c75088e2078e4d032a113c00383af1d9a14740d692290d6e46dc23c82d102124f3c33a866f1f05045e0038195075e03ac8a682710a3a02e40d586e7020a043c206840f1c9a00ac08884ff088a2b74099410f800e48a40ca80230446113c15740eb820a045c00380eb0c4a09c405c92290446103c015810f0561088e0118191055d045e0758613000e14740d5819502661d64206841504e903ae143828301d6041408b8222849b37140114117875e06543828117075e4e9c1758310822f001c0d383af032a1c1428e85450c26384c3ac86990d36045c26086990d36045c2f9802d000e06b41d786e709aa057c216824c8447088c003851d032a0ccc2a240eb800e48a4138862501d6088c207802303220414157c543006d06462d785d881d7001c02f86250e561be41419229075e008407581911c26103401184d5020a0aba075c40b01d50b46635835119a9064620c819125da0cd436d40eb9ce603aa167c64b200240da075c023020a04042a1803701d6486420c864a849b39fc12687d88563001c31281ab24521be42a1843b0746152c09942af90da00da13ac4d50a8909c602f82710c4a1022138c3af000e017c98e8ecc8483005c00d892a845313d42509159005508862fd85f91719082e2c891ca83eb378417041df8242048c5aa41d78c3209c405794968377459413841a585ba0d1c0f041a389b2065e31a8133072600247f94159876a0f4a085c3ab0e66464a077c1a5034e00a204bc3f3004501c6817939e804701c467280ef00462e0c0cb8a91021633e40ac8cb503560d2c4ef8c8706a236e41aa8c4117da21d458a407180462e0c0cb8a91021633e40ac820b1969008e0858cf9032e2a4428c8159196a03bc0d589df071e008c5f6889119e648a467b809701de06ac4ef810b19f2065c548851902b2) (q (ReplayFast.packedGroup 6 0xf69528b3b09ba4384586803c8343163401185890ba600a459d82e0810f008c00590928047068c2a181a1034616242c38087001616342c585d30baa001409581a70046433412e826d04072e345d385f91755008e0958023020a080a011c0231719069e11081a70342174c2ea841701724d7c0e1913d0036095a0d3c1a7044304148b941a7801617542ad92a70065068e2e983bb0352001c0d3800b0b0e175411084810345088686680070399068614381ad0342002c2c385d305861d020d0c5d52492163400580050b1217542c5826f050e161c09581a121a20bfc85a8f410062120411041a18b0e0a1c005826f0b1217540928ecd0e6e0db4416847703420a6216bc35118a90a668a09088850f174c003873a84df174c08f85870b1209bc6358125035a1cf2137c5d30b121634005826f000a0bfc868426f8a86047a0e6c0a1064d071602083fa834f175426c4199897a4642043c72b2549002e2e985d5010e069c689800b012e34b2005c0870ba6069c689811f0b16161c0058023020a150c1374023820a1172005c5d30b12162c043811f001643242a190be801717542e985870b16163404381a71a260a1c011811f00160664907854320f1066608f81cd042e066416b90491f823afc2a0857f052a0a7c14c82eb20de068423c8d830ed21cac38a88530e3a071426393388017174c2c3858b010e069c689800b02021172005c5d51da2021c2e981a71a26047c007858b0b0e0404005805e850f3db408f8543050e34b20e6d0870a86420a0d3c5870b16174c043812b023d04b60ed8f850a863dda043c58d0b16161c2e9812d010e11c47e583030146069c0bc80a10ec1069e2c380870b1604aa043c12d0baa021c18e81cd0bf619ec5c681ab22e6279c05181a7073a2a641808cbd1dda548a180c5d5010e06b418e41cd8baa021c18e812d0b0e07345c681ab22e615f44f341cd810e0c740d68087063a32f416990ab0a86425a096c45f0baa021c2c6858b0b0e04b400381f119b60c8c08e84711f960c0c1dc80a302f2073473e8970825b1754043858b0b0e162409580ef060a32f409581ab0a3a345c00692a51d9a1caca80854306020db409683e304ba4db43ea80391f5a128417843058b0e162c09585d5010e32f41698b8d001a345a180c543020a097217eca81028231e217dc08f28c10bce1a88c4e82cf11b46914083836a059a02dc05b01050bc668c8d791531059e7f7816720350b6e76f81b51df9051ea8083e30fae44540a382db1a9a264216dc2db174d0bae7bc90cf036a076c873925f217903de07b8dbc85b72e346d68baa85af076c85d42cf8aca156c1fa8df885930f8c3eb8781279a2e444318d308587150c86641df83be2632160cfa721ca116c86542b59ede1d2c7bb428fa1aa43040ed81d11efe43ac0818105048e42747e68fab20ba11642c2826b045a02d20cccf7f21aa43040cc90ee84df431c22d8fa084bf50f496d85df06d209148c5425da10642240ed8f6484b737840d741d383a6047a0eec3a70b81074e1b38631025242aa0e4c0ef035d05d602a801c815b07c41378007056202b412f81a51546048c79986070d4617cc2fd81c90ec6096a056c1f104de05040568123058102b60a081f104de001c1588385034a181c2fd81d30be617e417880cd015a0c0c79986a306b60e9c98a81dd051e0c0412e80fb0586148c0ba8b9f0be90ac608e814105ad0ab62be84f284df0bf40a0826e854f488433c428b8c6a00240998ff2841319ec10441e385f6078a143c0971ed507ee78e836922c1052e24e814a80c707ec28d83f929b900662f280630b4e0a9c4204011a0720a1c1568019206a004481d8005051620a48a5905502023e42145c2ad0562004481d8019206a15dc002828b09064b7481f859f04310ab67d8828b002240ec00c9035085e3d3c1588005055a151a158c28b085e3d3c008823f2075006614584351e9e05ac0b68fff1fb20064157c1a900510a2e008903b05163d3c0da80048517004481d800503a240d491880490aa601bc820809120861a4c10b824b0b42360c6d384b323923ffc2c88325207a1b1c33b880505150ab622c8f9102da05ac7ec924f1ffd0aa623e91b6850f150c822405d86c60582008c005241e3ffc2168287241e3ffc2d7842d1f5a154c259904300ba00442f09041042e0914349902b064216a440e806480bb3eb414489031c8e017429f905e80bb391c144890300de10b4154805d0a7a4112154d03f0aa6410c1448fad241e3ffc7d882a9048a40ac15e8321067e4a1a154c543232d0a2621684d8850f3d3c0ed8167206a494c7ec427fa45a1e3213dc01d00a6021213ac15f063647f46c642739b1e4a645c0915284e3097c12dc34d0335096626780d284af128406d40bd817a1b3421e423b8b6a4a9a117c86506b203c41f681c8823709cc08d89ff01e5088e006873c810710740414219883a1712107c41d060d081e20e83f6827f10742e54081883a04fa011c081004507a6211802283b7108401141d1883e008a03fc07f004506d6212802283431a147e240db8a46036a0cec39f0621066601a83868317023c1de406380c609fa05dc681017505d62b4820e82e706543ac410b8216001a067c371019d052e1548006826f0b240034125832a54ca08bc175040d03760b980dc821b043413d81a712bd) (ReplayFast.packedGroup 6 0x2039c1050039017607b8000805306b40004027800236f4214810122ed008e25187ae801706ac00040098b0e3832003d177000300a40d4800b0002009c08f8007026618d41c980091fee3f8c33e8fea801700a40118027000e002c39d8de0801706a401180730142002c0bc80ab00e6009c08f81f1000e1e343c9911510e63c2c1d2813d2702044a005c02300e602840d481790016009c08f80ad012a0ab407880770ed20174a2880f30292032a04ac0ab00e6002c013811f03e217cc08b85f901f609a203bc02300e6002c09d80c9035201dc0bc922d10de1e3404a80d1015602a400583a7004e001c174902f03ba518c0bb4095804e047c0f8809528a2046a068c00b027601cc03b922d0f1a0174a2880f4819302a400583a70002073c7029221007101760f882708047032402e80d101920f3c0f880730002378408491670636008c17480ab00160e9c01380070be6054c016862b03720532084c71b0e2a142a068c0c900e6017443f8aca81970b2c80240c98156002c0008027000e3814082912103f23aba055c0a900e6002c1d38001000e03340559129039e3abc1ba80c91c0a0fa401c912124423d44745940f280502ae05580c98016033405481c9052e034433989068157017400580cd06e601cc1d38001004e047c0038de105d20f2439d90ed0a4e142c38a85670c4e02aa054c0b9001501ce00580730051002e0548027000e1cec00581f1055e06bc15982e08153002c0008027000e199434e86310045002e09381f101920e0c0bc80a9037e001c193824f025e0464090800b03c103260d480a9804e047c0038129077607240e980cb0a0e000401390a5023e001c1159175212647dc33890ae8017009c08f83c30192219416f81c1033900060058001021d002e08e81e3000300a408481a9000205e422984f30152028c7324001835205e40008119025d000600081090486002c0039223033904be0138007064e0734303411d800204241218007023a0ba401481a9073e06140bc831302321a8c7998326823b00a4087c1a90512001c0cb410980ba009c01481ed029d03f62f0800b0bb10006000802701fa002c047819081fb009c00084310bc10006000802880ef009c08f81f1000e01dc08e40fb83e20d7c0c7945101b210e408940f1804e047c0f8819b037a067c07d816e8143009c08f81f1000e0474158807781fa37dc19540018352009c00083cb079e0f9422982c30492070403b935705c101de0bc8027023e07c41178126800303c40d48179004e047c0f8800702c2002c1248001014201dc0a094d9025e073c1cf81d5230a251499e825b2272473c2b3871702a6098c75c84450702121408081891c4a497c2168471021e4f3c08483670d4604d433a8f3302da3dc20a9c5f30bd600b495a412f814203c40b0814129b2002c0a983a1025e232c47c85ff065e17cc01690ec825f054c1d080a1004e06a4078816104920004005833904da0dec097815c82a70284078816104920504005802727120a940a9826d02bb10b4042415383e2467418d4141804e001c39d81f4814306940038327035203c40b08249039e05e401380a10c0e048c15d40f1804e001c10b822701e20f9439d858d238a49ec2918363004e07c40f6833f0636079a09ac027023e001c0a982c7065503c609a80f1002104d611c8182822f009c003813481e3086c1198f5881c7170c41587f102ad009e0d080f503e2009c12740a98ec617cc15640278052095c28c802708a607c40bf80a905ea0ca416e9251028224e43c6879322e24454439884d11c6057438740dd8c7e18f4424402783e2001c01381a1005203740d4817901c6047407e82b902a5038e01480dd035205e41cf82e903e235ac071877b049d038e0d080f481bb06840f88007005201dc093835f0792009c157817903c2038c0788117023a0d240a980dd0645045e18e8165037d03c60f8835f000e03f407881650225038e0d080f503e2093c15780070346078415780070a420e4c0bc800720ce00243bf8f3308a1009e0d08117000e083401481a902f2009c44f8326804f06a40038215249a39341e482e9074e038c151924f28b2009c358940f04223c9a10ac3c905d20e9c171420d842a01dc10642e395b239b49668825281e3c9c7828e8a854746cc1e482e9074e2b640c28e6d104a5034a078b8b1e4d045e01481f1000e01dc093835f088603d40d481f1049e01dc093817903c20f241ca8dd30efe44444358ce126fe0a8c08b42db9d9e0afa0ebc43f0a42075a161c22702c104be899812f00a2012c1b542a58492094402893888533140c399854484cb126c77541478e5e051c88882c30faa1efc15241478772218caa286ef1732051c33288310d3a102c31882650155051e1dc86ef16920b343df8299028d0b0e3c691110faa3744302835106fa26345ae8ad305d24de46b5429987721f5c27b886313190a2e3978d58850f05ec015426f840211745c6426d84ca0c7c2ec42658bc2002c89c419385b635fa092c43d024905561dc81550325095e0d481788443126c28a814305c608da101c3c7072d069e1328e6922b5068e1c984d3051506869808028810f116c689403d88d21132011c6890156047a005c5d30b12161c2c6800b0046021c0d0858b025600f4952800521c22c3413682030ec60b4463885f91895)))) (q (q (ReplayFast.packedGroup 6 0x400e8f5d0b7a03f2017c0d920de00bc0838f6b02d605b4809924f1fcd00be2de8d832106000472c9049005e42e433e803b0ed204140038f9f1a2609dc22e829f002202ac85e87ad23f500ee84190b90cfa3964824829504ee209a017ce590016000412280190bba1014010802f008645cc238845d04022e1c7f3401980da4a42000c001020a019a000c0010076002c2d7801910da4a9c926808480ff233c0b84001807602b40dc8001022e049c34392b680f3075c0954001873204f40808d83021e04840958129052600045684067807606e4033810700323eb2033c03b00323b42023d09503a2420a01dc01d00de00ec0878001020a0234081800b0052003c028801101a21a248918479224a13fc82b84c7005e06a422e804704523d6c5c6806703a5014687590c103a2435201dc01d020a001a00cc28f002200641238105035100660448217051e03440078685002201e408b81970132026c00c9557020201d42a781a901da11ec1739057098e00ac02880848033097433480db01a641bc7b590bd00fe006401d8fc102023e7a06dc4b31ede41c4019881f0996434a069c57b03b635fc7ae8f790366169c00c85e51e7a13143208f7c813742ec09690cc813302242e9828f01e61a140088079022e002c12181a90202192c24288b701361da44168e190ba1022614780f30d0a004403c85af0bbe16340d48105020202248a4887f07a24e4c76787d881130af4a8f955715c901e614780d31ae2162408b800b0b5e004435881830c6a1a64266807901de02641238089236623f412f815b004a035c0d4409981a21a1408b80d31ae216243588699099a03bc03c80f30c6a060c2b480fb00223834005809904ba03bc08b84cd00f2002c06988fd01b648340ad87e3004a0b9c06b810681b7045c266807901f2036c96d8f2903aa0b9c27f902f0136041a06dc0ef00160e241b782e7020e028c0e98067131a28ec5a48bad09a2548a033c2c517ea019c4d040998c6a46cc72281ad061e493c04c80f9049202340d38e7e81733cec7a982771ee901f603e8fed036a0f9a048c6710cfa421202bc07500ad004600886f90122036c06f4091837a03fc0df806f00221be42c780ff0156040c34181cd0c9602e434b80910c69037e0de80ff037d036e037940f08350246048835c812f04140bf4091874e46940488e55005500460de80ff02c215c42ad85910b260074037841b01ce036c0088573171a025c5c8401181ce06f40b085710ab616442c980ff003a01bc20d80db0c621bf40978103020a002c07780290aba157c06480d1001e037c27e801108f2415c0e04011803a004407286d906ba0a9c41640e583fa0f4404882bf01ca1f6206fc631025e17cc016801d00de106c74181a7002245b473f832d06b900460a8821f030a004484190952132037c832418582a206140e8819f20dd06160c290b881b703fc00e8103020a00a4133800d01721cf474480db043e05fc0a881e103a241bc0cf908283c342e482c8fc903bb116405a419f83a2168c9128fc082ff3e8c86590891f860b6483840dba2da2c04044822901b5039e0b0855b037a16442c9855f0be61a0c30d80e682a33e7c0e88fa681cf042407d80f301fe0074037841b033e03bc081950f01ce1b641ae91690016074c18b803186a200c2073c44701fe0074005810901e6074c073802f00720c5c1a740e781e6042400581d30206039c07780fb019203fc0108e7302a20bbc9cc811902660d740e481a306261aec1e1838902fe2e3417889e70c92345a0bfc10902fe26342248a0a82ff0424303894902fd074e66d8b7913a6205c65e41c1805e00e418b87d882c306f407f81c101e603ec084868302c2537400e806f0206073400e8103020a02e432588b703a639640fd876883a722dc00e810301de0af41ee81d3008e0a14140913483a722dc1258158839b09f431985e92a1d05860e6801d209e058413d41cd9b06002c2f98103057a555c0e4c9a1183220dc5ff41c1837a03fc05581bfa9ba0072055c06f020602ac20d81bf001a18bc2b4909a837f18ac14e8dfa837b16bc34380fc812f025c85a41b9815a11c4237868709de03c20d7d24f1fd106b618686fa835719f433d90e483530a3413741a5822e069414380b6834b02b40be912e834725943038abe834304d43ea419fa1a243a40e890be833b045c34381270915066e128805504a5065e8688f7b03b642fa0c8c053109506167d390e708b219d46894183a81e489a000c2990001051e0a3800082ff0a2c000412b825600020bcd14f0001059e0b38000825b04b4000406380c600020bbc273000105be12c800081d703ac000405f80be000204ec09d0001059625c800082c3090400040d381a6000200fc01f000105761eb800080b301640004153925e0002060c0c10001053e79a8000829b2504000414989ee00020a0c377000104f6474800082774a04000413588da0002097c8f5000104a66de8000824f230c00041219b76000208fcdb3000104769148000823747bc00041178a360002089c4cf0001043e28e800082131ccc00040fb8e5e000207bc51f000103d6395800081e71ce400040f18a8a0002068c5410001032e29f8000819314ec00040ad8a020002055c3f5001a435a054c0011d4e179c25c40a1a86a1c7a04ac255041239dc86d40778a72) (q (ReplayFast.packedGroup 6 0x405400b901f036a3d2c010901c802f001c001805b2029001e0158007000640547208e430b5e407440380170d0200f200bc02b0b5e000c80a80071c86390480e8199100e02b400b868a8057001c056844b000640547208e43203e06d47a5901d2462154c0158047204e40a410b90250aea169433880e2800f000c80a84270241000e01a8003015a001c1f88e4103b63d2c2d7806d00f203f201ac007085a048400140078006001c01f8034800f0fc4003403f814a407a01ac003006a010c80f857700ce3904721844b01021fbc8a58207007e3f5c028801e806b019c01a901e800701ec8088003000204147c784310082407a03dc00325c1016e001810f01e210dc2c5807b0235000e05d80031e9606d40ed901f23324052001c0bb00de008480a806700b6091c8089003000604147c740038b0a116413581570fde452c3b7917d038a000c9798123042e4a147eb40bb885e109c80a842d203e00d4052c67d202100d62bb8f4b006a404411e820f0fea1fcc3b5882f03ee08647d7859f0906409202dc05b202101ee02988ae80b7043c334867b0cea408c81280bb0b56065407e842d01e1012e9708f4b203206d411f8427202a00d405290070b7a01ec0da804b1c82390c94e818705ea04c49fe8101004a007c7d780d700b64d1c3b281cf202245f40e59002814b40640da8427202a0294808405d950e050c02e40d1805202d4068868d03ca04740ac87d905d2002c03283ab0b6616dc13c8275067d036e003801f082e05ec06140d3822e044c09340d18bae173403287d881830f144ac40af8106025c05a408395822ab428a807307d6020c55f8109023a28ec1a88a690216019454c84d5067636e4529408381122b041a8834b14d229d444f8a3b0c9221ac9b284ad102e2a645298083243501ce0148a8700020d54511808f0bae062c0ba82fa80bb3a6466e86c5150d01460c393fc809f051417e402f998a274c7c9877f199a444400a401d822e104420980af0a61002600e821724c600ac0048f14805701bc729401d815a45d4082802f005603fc00e402f842e04ac01585af0d0e4b1a015c0ad024200bc0be817b1b4217cc95e812b009e0ccc015402f8242085c004843f005e006c0288105019a05dc0b14051800e109c0a6402f8666002421f810f015a030c95e80070416109c0ec802f0762014202ac17b0319002610b805524c6085c02a812b0012367c00f812b0b0e02b48ba887f00f6017406184a30d4d015610b8055046a02b403d8e5322ea010c31c807280ab015406040c59a2e279c67f8d191532080c68240c182562e0400340b982224ff48f1804b000d02de9fe801e816b13540004049884e012204dc19b00390266065905e812f4c0407d865302a650740ac40938542229c5564089877223aa042c38f0722282a041c1490fad01960a5817880c316842e191d300c900be056802f002f0fe49a880610036005c1d840758936048c3a88f9280db01bc89281030251019e80c81d1203d018e08b811301e1018623194dc80a3003c05b404989824a9c11d84030ab604a4203801b1b99011e037905f224901160228049008e00a416880ff00a23da433d8f7280a3002c09980ff00a219ec8864051801604cc07f816d1fc9011e0148046809301240058132809303fc0228f8502da3ff2023c0ff29261f62022c08f00521f62020c67d08e900f6095843f015a190c017403b8976007a017c11f003e013c203855f0ab6215a010c049263d005666e8237150d00164fc896506162832000c0050002004602481c7020a0532002c001000a041c007804f2692101c82581290abe064c00f801508ca043c20b803c800b00147b28f6f020200042418f790cea00446c18ed1004100460028f651ede120c7bc8675020200040178011023e000408080051eca3dbc2418f790cea00bc0088d811afe19140628f4302d23d22008cd811afe344c15a801100c500be24180050202000417281171eca3dbc7bc86751b0235fc00080410d1206ec2de80219eba49cc14d80b8800b008401d810101de00040da8005005e03bc080803b036a0014241800105ca0104344864501050106056819d2579001603a808d090600040208117098e01140ce8004808b000434686891dfe0fe40084041808a000201dc0ef000200840da803b00820116953831b03dd01060808075011a000426380410b16383400f91988083040403a808d0906000484a90e71dfe19d4173801f1bda0b04689403b820200040608084805f01d4768841b0106156c94b402182020004060802e800b047c8cc400180da00740008835003a00040818fc903a23f02000c06d00a201b40028047000200840689175002206ac01d4021820a008201dc45d1a2500ce37c862c800b01b40029089004207ac06c90cb044a025a017c16d1fd10086000801d003316bc07e400581b200bc8388005020e3dbc0b681af0065001600585bd00f6000472c8005048a00642ee84050042010c02281c3287a08040ef8fe8800b39646c18edf1dc600ec80b84c7003e04140029089219608c485a85851f46158c05a845d0022014201dc0052112432c11890b50b0a01040d88061020a15cc7d191bd01261e5c3cf874f25164aca017c02f03a2076c01d806d20ee011c72c9059045a019c0828fa680db16bc00080fc80cf161413581dc8077) (ReplayFast.packedGroup 6 0x7407f8009008a05e45c980d5164900e6017801d0002044c07f804502f200ec0158033071e03bc00493c70efe1e248888869007e551413283f1262600e43ef8abe807f350c1c793c70f1221a41a587df1656326c44f8b9880670e3c0778abb1a5a4f1c3bf91112a8a34f2015c02f0052335400e80ff000200ac00e80ff000201140bc803b005e4c4c23880a3006500ee017801d0016000450280ff085a025200fc00b13e10076005801d003e00ec01189ea807700740058029003e273401789ef01de257400c8059131900c601483ee803f007c011c40b0001007e011801d005e002c077803112c6043402c801f131900c6011801d005e002c02c898d006200fc01d814313ee0684490403f80460074017800b006200eca2891110faa2484502403b8016282400c89fc80630ee4005812f140a218c00c89fa80470074000812b07fa02b4014800b01de2564087843f257a04042058485018218dc207917100aa030c01189d6803b02b495e802f025600c401d8123007e028c0c0877f08ca02fc00083fd07fe0fc4056802901de007403a8a81026a334201fc0cd005204bc66d860719aa17ec5bc403b806200a46624031800204ac1f8802f005203bc018803b154609949e687810fae00d40448aad12e2034c1118a3a807700c4017803b007b0d44635838f0052355c1ed80171a5a21d49e684d1182d00ee1aa80010256016401d808f0852026a01dcb2315a601a49e6403186960d441aa812b07e200bc00580ef01ee04bc093803d006209945f98d3d155a2cac6a1803b193500c6017835506a20d2c09780f7024e00f49e687810fae048c00580ef006213c455d81a3157e288c53486d30bf61efc44f82f8806300bc1aa8351069604bc07b8127007a4f343c087d7071e00a4a69803107b60b4400b8d55113e1b4c07c81f2806300bc1aa8351069604bc07b8127007a4f343c087d7071e534c1dc86e912e20b340188fcf175600de60c8e5b18e100c6017800102560d541a8834b07fa04bc07b8127007a048c00581471e66033448e803109e600dc1d4403d801603bc5518d2d1646324462a8d310077227c0a3403981de28ea01bc00102560ffc05680cd013a4afc038403581de2aea019c02919b62de41098cd4805f04ac00080350d121a3c08480ff0856102c0778073006618dc00080970052002c241810701460334017803706aa026c59540378016000404b80ef028638cc8b89111000a35643248bac806b10a400040338002025c01483c707723372015c4330129008e05680230555004e31886e7002613fa00fc2d301de002c00f8fdf0246259400cc5170031007e00f800b01de0b4c2598001249a47f4805814306aa00dc0478a190272253a00fc00b05a63a7474f801f018e02dc169801f020a4f3a00fc00b01de0b4c33484b3003e0c6c8d993cf01de12cc18d800b236602b474e8e9f04ce0004007808f00d603243b88115040213fc1fc8441006612a200fc2d32016007c0b48fde803f002c1698e9d1d3e02e400f401982860552008c10f055202ca003c0ff000500060008019000203fc003800101fe004412640218032041a003d20f000d006607f800e8023000402480ff000d003e0088001086200440078000802310bc7008006801f10ac08290d5218243ac84e80411f55001e0038103000e0414003806f0002003c04680cb0016011c05a864300221a3434585af0be6161c99584470c96091401c9037057a1acc099806503910046003806f011a003c00080cb008e00a42a980190042396415e86b3067e004486d90a521f619d400b4011800e00042a9833f002200ac7968bd08057074404880168043000400c800700de023400780cb008e00a40088021250a3e6c07481d101220f6a010c0010032001c05a806f011a003c0658047005201dc12585bd24ee00842af802b22da00d42c7882d2a620b6a01ac095002d00ae003800f00de023400080cb0c8600641258447007216f4014800b0aa600440fe82ed05de038419e831306ea2c0c14880951a2607cc1a14021800e003c037808d0002032c00c824b00ee011c93b8029002202ac14680951a260d0c00b81fd03e5005e2e38ca880230044003c001001e005c01080071ee6365c0e88f6d0056032c02b9349020d00ae6cb8034800f16fc00781e9036a42dc77c802b000d00d6007802b80761352010c0170b7e0004001855b004207a40da90b71b5601f2010c5bf0b7216f42da800f1ee6365c7c38f611f1607443388f6d00423e242ba80610012460410e40218ab615949d386b109aa10040ca817908c6190a00bc02b1f0216bc00084d5005600046cb800f00be00040158f8101fa005c0cc80210d023e1c79f84850b0e111c7b4829f0bbe085c8cc8f6d0cd2002c08380351eae00f4133807e807b0adc04f4035809a377a010c02b0002365c007809900563e0434580fc802f00040158f8101fa365c00780170332008200bc0ad0b5e005c0cc805724ed00ae0b58002804316bc056812b087e1a040eb850c802f0064056868126664af2003d1a100f9000e80c8003202a001c02d8017000640542158427203e22bc00b8003202a109c010813b0856001c02581911f1e408c33b80868043005c001901508563d2c2138669115e014c025823f1f1e04fc41587f1021e0204078845b1096408a00bc0070006))) (q (ReplayFast.packedGroup 5 0x24077800100e6044c0574007800e00d2008c0ef00522a1a003c0ef00522a1c0778aa3001200149e6878910d20e3c0088009000a03bc55f8a99001a001a008ce291531002600580ef12c9001e09c8a3a800b0014014800719b6004400485f311c6219c3ad8d671989001e000840b001a00440028029000e04bc00f8b73198238ac3bf80050052334407781351501007e002802901de2a1c00380050052331409780050052007a003c005005203bc0038cc5199a2a1c00fc22119b9001e07f80090c22188c002802901de05940af804f000d005e01489d28023002c01489d3000b0024002861d002e17cc0058023003e004401d94b510ba3bbc4fc4005802e001400ec00b1409005e002801d002e002430e80ef007a2aea00bc0090c3a188c01480f701ea02a400b401d800a00242f9800b0002007404b8d550506181a00ec0090be603bc011801d0106009c30388e3024605a442e80b11a65009e6a195450f1a3644698401d8046001401940118016282a002c0110056007400485f301de022401c80cd000a37c40174005801217cc00e802b01de00040088089007202b401486690e7a018c00783550016029c4bd80051c0a18dc013401180020d2c1aa802b003a00242f9802d015a002c07786e901ee00ec1dc8039019a18540ae802f014e25ec4e2912105d209841ea83cd0ace1ac40c48011267100be01d83b90072002c042834b06a2048c9e686070f0200bc3eb81b68077002c07781a30246259201cc00b010a00e44c68863141500e609182c90c0e0b4c5d5402b80020024311802b069600e407b812f01ea02a40898c9a80730d2c1a883550cd20074015800d00165404004802901de03ac044803707c61f543eb8781278e029c4bd8965141a271475e80bc806f03bc16982cd14762b4c5d68b5d16da21d45a4402b8012188c00e800d005600dc00c8221175900de00580ef147602244b2866b1c5500ae25980ef01ee03d4054815f0542000a00ec01d005600340778aa300322e42017c037195900ae00e80090be603bc55195450f1a445469888e3003d0076015801d1a6100ae015803900121be401780c900121b9c2f9802d000201041fc849f007501063738041093e036a020c00100771044092402b807203d4006802b171e059c0ff4039800202b40318d1e805f008c179401d803a0b5a015c0ef154500760778aa3003e0ee400080090be602b43b0860711c6395c58780a30232217416a8169019e44440c780d904c2041c2bc8acd163e022c11481a48013000400e81130072347c000801d01de00e4551802f0226011401d802b0066551400c800904fe2e42004c0390002) (q (ReplayFast.packedGroup 4 0x62c1028064802300040018097001628344f88011004627e2008c221000d003e0048005279a2e446e38cfe8013008c01880010006025c00380050052002c077891f19ba33341e3814305ee08dc02e9171186e1e343c9800d074e1e0488a887319b6210c6b3884d11c61c3c5ef857b0d260372001c00b0012000c00b40098012000c00380050016003c01189e713f236b43c59544801f000c0058009000e003c6e8898d001a282a007c023000e1f5488895450006002c4fc4009803a000e004800300523352004c003000a00a400580ef000232f400481d316f23a64633877f17be44440a78015081603aa004c0050052000c0068cdb06ca3312001c0230006003c004838f00521cf4006800706aa0d441a58011006e3ba2001c00901de006400f80030036024a00fc0ef0036057a00cc00f0012001c0068011003255143c68781279a2e42008c00d0052002c07780ea801f002400780110037001c1dc835506a2009c4318013072e00fc5f940139646315444f8b908023003c00383b9004e0d2c64883971935003e07b800501de065400680f5059e00440af800f02f205cc2f380a0801f003c0058133013d004607a8001025e0504006819501ee00140058ea707aa04dc0228483004211e400980250036035a004c001081600ca003c0070022) (ReplayFast.packedGroup 2 0x8c004800506960d441aa800d0022001c1dc80010006025c00580ef004e031440b800f072e004c648400f80220034077800b000a00040018097018a00240038027102e0d2c1aa8b9917e62cac44f8c9a801b004400480010006001c006816f0212003c3bf91112a8a0d2c5f980d11936)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37382 : (runProg 6 (evenMask 217) (s37382,get4 s37382 0) p37382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R Z7312 u104 104),(R u1 Z3 1)⟩,⟨Z969,(R (R Z5184 u60 60) u124 124),Z969,Z969⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5570 u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2753,(R Z6188 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u12 Z156 12),Z4135,(R Z7629 u64 64),(R u12 Z156 12)⟩,⟨Z1128,Z5262,Z1128,Z1128⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5661,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2867,Z6430,Z2867,Z2867⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4442 u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 Z1323 28),Z5362,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2357 109),(R Z5800 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3205,(R Z6634 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5089,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1496 93),Z5469,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2530 49),(R Z6004 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3452,(R Z6873 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3771,Z7390,(R u65 Z25 65)⟩,⟨(R u28 Z994 28),Z5204,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1831,Z5589,Z1831,Z1831⟩,⟨Z2776,Z6244,Z2776,Z2776⟩⟩,⟨⟨Z244,Z4202,(R Z7674 u88 88),Z244⟩,⟨Z1160,(R Z5294 u106 106),Z1160,Z1160⟩,⟨(R u109 Z2122 109),Z5698,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R Z6470 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4542 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u28 Z1368 28),(R Z5398 u106 106),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5841 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,(R Z6670 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5112 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2577 49),Z6046,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3496,(R Z7000 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R Z7509 u88 88),(R u1 Z45 1)⟩,⟨Z1018,Z5222,Z1018,Z1018⟩,⟨(R u109 Z1905 109),(R (R Z5614 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2810 u39 39),(R Z6290 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z282,Z4277,(R (R Z7753 u44 44) u64 64),Z282⟩,⟨(R Z1199 u88 88),(R (R Z5311 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u99 Z2224 99),(R Z5732 u106 106),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3016,(R Z6544 u44 44),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4699 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1411 u92 92),Z5421,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u80 Z2477 80),Z5859,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3315 u124 124),(R Z6756 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z883,Z5132,Z883,Z883⟩,⟨(R u29 Z1566 29),Z5520,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2649 u60 60),Z6090,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3553,(R Z7130 u44 44),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,Z7559,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R Z5240 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1948 u46 46),Z5642,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2831,Z6384,Z2831,Z2831⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4349,(R (R Z7811 u64 64) u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1255 29),Z5334,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5754 u106 106),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3051,(R (R Z6603 u44 44) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z562 u76 76),Z5068,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5442,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2510 113),Z5958,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,(R Z6817 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z930,(R Z5158 u106 106),Z930,Z930⟩,⟨(R u28 Z1611 28),Z5540,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2679 u124 124),(R Z6144 u44 44),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3633,(R Z7233 u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R (R Z7335 u88 88) u104 104),(R u1 Z7 1)⟩,⟨Z979,Z5189,Z979,Z979⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z5574 u60 60) u124 124),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2757,(R Z6202 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z179 72),Z4146,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u72 Z179 72)⟩,⟨(R Z1142 u88 88),Z5266,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2042,Z5675,Z2042,Z2042⟩,⟨(R (R Z2889 u88 88) u104 104),Z6438,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z4462,Z406,Z406⟩,⟨Z1343,Z5369,Z1343,Z1343⟩,⟨(R u109 Z2365 109),Z5806,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3209,(R Z6644 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z710 80),Z5096,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨(R u113 Z2550 113),Z6012,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3458,(R Z6882 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R Z7397 u64 64),(R u65 Z31 65)⟩,⟨(R u28 Z998 28),Z5208,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u99 Z1847 99),Z5596,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2780,Z6254,Z2780,Z2780⟩⟩,⟨⟨Z264,(R Z4227 u106 106),(R Z7680 u88 88),Z264⟩,⟨Z1169,Z5298,Z1169,Z1169⟩,⟨Z2156,(R (R Z5702 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2965,(R Z6478 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z478,Z4574,Z478,Z478⟩,⟨Z1380,Z5404,Z1380,Z1380⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5845 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3292,Z6680,Z3292,Z3292⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5116,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1532 93),Z5505,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2590 49),(R Z6056 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3503,(R Z7017 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R Z7524 u44 44),(R u65 Z65 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5226,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),Z5621,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2816 103),(R Z6356 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u72 Z287 72),Z4298,(R Z7767 u64 64),(R u72 Z287 72)⟩,⟨Z1206,Z5317,Z1206,Z1206⟩,⟨(R u99 Z2233 99),Z5738,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3037,Z6552,Z3037,Z3037⟩⟩,⟨⟨Z531,(R (R Z4726 u60 60) u124 124),Z531,Z531⟩,⟨(R u28 Z1418 28),(R (R Z5428 u60 60) u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2491 49),(R (R Z5863 u60 60) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,(R Z6772 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z906,Z5137,Z906,Z906⟩,⟨(R u93 Z1580 93),(R Z5525 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2653 u60 60),Z6106,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3585,(R Z7152 u44 44),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R Z7574 u88 88),(R u65 Z115 65)⟩,⟨Z1105,(R (R Z5244 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1968,Z5646,Z1968,Z1968⟩,⟨Z2840,(R Z6398 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z328 72),Z4362,(R Z7820 u44 44),(R u72 Z328 72)⟩,⟨(R u93 Z1281 93),Z5339,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6610 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5072,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),Z5976,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3357,(R (R Z6828 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z934,Z5163,Z934,Z934⟩,⟨(R (R Z1654 u88 88) u92 92),Z5546,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2713 113),Z6152,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3672,(R (R Z7265 u44 44) u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R (R Z7342 u64 64) u88 88),(R u1 Z13 1)⟩,⟨Z985,Z5193,Z985,Z985⟩,⟨(R u99 Z1799 99),(R (R Z5578 u60 60) u124 124),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2768,Z6210,Z2768,Z2768⟩⟩,⟨⟨(R Z191 u76 76),(R Z4163 u106 106),(R (R Z7664 u88 88) u104 104),(R Z191 u76 76)⟩,⟨Z1146,(R (R Z5274 u60 60) u124 124),Z1146,Z1146⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R (R Z5690 u60 60) u106 106) u124 124),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2893,(R Z6446 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),Z4474,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1354 u92 92),Z5376,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2385 45),Z5810,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3235 u64 64),(R (R Z6651 u44 44) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z5103,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2554 113),Z6020,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3464,(R Z6947 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,Z7495,(R u1 Z37 1)⟩,⟨Z1002,Z5212,Z1002,Z1002⟩,⟨(R u99 Z1854 99),Z5602,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2784,(R Z6268 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4243 u60 60) u124 124),(R (R Z7686 u64 64) u88 88),(R Z268 u8 8)⟩,⟨Z1187,Z5302,Z1187,Z1187⟩,⟨(R (R Z2162 u44 44) u46 46),Z5707,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6488 u88 88),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4609 u60 60) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1403,Z5410,Z1403,Z1403⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z5850 u60 60) u106 106) u124 124),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3299,Z6684,Z3299,Z3299⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5122,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z5509,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2605 113),(R Z6072 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3528,(R Z7083 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R Z7542 u104 104),(R u65 Z69 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5231,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1930,(R Z5633 u106 106),Z1930,Z1930⟩,⟨Z2820,(R Z6370 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z291,Z4317,(R (R Z7800 u44 44) u104 104),Z291⟩,⟨Z1214,Z5323,Z1214,Z1214⟩,⟨(R (R Z2290 u76 76) u106 106),Z5742,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3043,Z6560,Z3043,Z3043⟩⟩,⟨⟨Z554,Z5058,Z554,Z554⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5433,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2497 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3326,(R Z6798 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z921,Z5143,Z921,Z921⟩,⟨(R u93 Z1590 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2666,Z6120,Z2666,Z2666⟩,⟨Z3595,(R Z7169 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R (R Z7605 u44 44) u104 104),(R u65 Z125 65)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R (R Z5650 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2846,Z6410,Z2846,Z2846⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4378,(R (R Z7831 u44 44) u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1293 93),Z5347,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),Z5782,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6618 u104 104),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z618,Z5079,Z618,Z618⟩,⟨(R u93 Z1488 93),Z5453,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,(R Z5984 u88 88),Z2522,Z2522⟩,⟨Z3375,(R Z6858 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z955,(R (R (R Z5175 u60 60) u106 106) u124 124),Z955,Z955⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨Z2731,Z6164,Z2731,Z2731⟩,⟨Z3691,(R Z7274 u44 44),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R (R Z7376 u64 64) u104 104),(R u65 Z20 65)⟩,⟨Z990,Z5199,Z990,Z990⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5584 u60 60) u124 124),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2772,Z6218,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4178 u60 60) u124 124),(R (R Z7669 u44 44) u88 88),(R u65 Z226 65)⟩,⟨Z1154,(R (R Z5282 u60 60) u124 124),Z1154,Z1154⟩,⟨Z2083,Z5694,Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,(R Z4527 u106 106),Z459,Z459⟩,⟨Z1358,Z5386,Z1358,Z1358⟩,⟨(R u45 Z2398 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3244,Z6658,Z3244,Z3244⟩⟩,⟨⟨(R u80 Z756 80),(R Z5108 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1508 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2558 113),(R Z6028 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R (R Z6974 u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R (R Z7505 u44 44) u88 88),(R u1 Z41 1)⟩,⟨(R u28 Z1006 28),Z5218,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1864,Z5606,Z1864,Z1864⟩,⟨Z2792,Z6276,Z2792,Z2792⟩⟩,⟨⟨(R Z273 u8 8),Z4258,(R Z7748 u44 44),(R Z273 u8 8)⟩,⟨(R Z1195 u88 88),Z5306,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2214 u35 35) u44 44),Z5719,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6538 u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4671 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1407 u92 92),(R (R Z5416 u60 60) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u80 Z2468 80),(R (R Z5854 u60 60) u124 124),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3310,(R Z6712 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5126,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6080,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3540,(R Z7106 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7546 u44 44),Z88⟩,⟨(R u93 Z1070 93),Z5235,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨(R u103 Z2827 103),(R Z6376 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z300,Z4326,(R Z7804 u104 104),Z300⟩,⟨(R Z1224 u8 8),Z5328,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5749,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3047 u124 124),(R Z6566 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z558,Z5062,Z558,Z558⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2505 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z6806 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z925,Z5148,Z925,Z925⟩,⟨(R u93 Z1594 93),(R Z5535 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2675 u124 124),Z6132,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3617,(R Z7203 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4130,(R Z7614 u44 44),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1119,Z5257,Z1119,Z1119⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5657,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2853,(R Z6422 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u103 Z342 103),Z4406,(R Z7836 u64 64),(R u103 Z342 103)⟩,⟨Z1316,Z5353,Z1316,Z1316⟩,⟨(R u109 Z2324 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R (R Z6626 u64 64) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5084,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),(R Z5998 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3386,(R Z6865 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z960,(R (R Z5180 u60 60) u124 124),Z960,Z960⟩,⟨Z1736,Z5558,Z1736,Z1736⟩,⟨Z2748,Z6180,Z2748,Z2748⟩,⟨Z3710,(R Z7282 u64 64),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R Z7319 u64 64),(R u1 Z4 1)⟩,⟨Z970,Z5186,Z970,Z970⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z5571 u106 106),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2754,Z6193,Z2754,Z2754⟩⟩,⟨⟨(R Z164 u8 8),Z4137,(R (R Z7645 u44 44) u88 88),(R Z164 u8 8)⟩,⟨Z1131,Z5263,Z1131,Z1131⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5662,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2868,Z6432,Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4450,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1327,Z5363,Z1327,Z1327⟩,⟨(R u109 Z2358 109),Z5802,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3206,(R Z6636 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5090,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1497 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),Z6006,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3454,Z6876,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3773,(R Z7391 u64 64),(R u65 Z26 65)⟩,⟨Z995,(R (R Z5205 u60 60) u124 124),Z995,Z995⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨Z2777,(R Z6246 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z247,Z4203,(R Z7675 u88 88),Z247⟩,⟨Z1164,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1164,Z1164⟩,⟨(R u109 Z2128 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2946,(R Z6472 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4543 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u28 Z1369 28),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2420 109),(R Z5842 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,(R Z6672 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z807 80),Z5113,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1529 93),Z5501,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2579 49),Z6050,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R (R Z7009 u44 44) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R Z7510 u88 88),(R u65 Z62 65)⟩,⟨Z1019,Z5223,Z1019,Z1019⟩,⟨(R u109 Z1906 109),Z5615,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2811 u39 39),(R Z6292 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u72 Z284 72),Z4278,(R Z7758 u64 64),(R u72 Z284 72)⟩,⟨Z1200,Z5312,Z1200,Z1200⟩,⟨Z2225,(R Z5733 u106 106),Z2225,Z2225⟩,⟨Z3017,Z6546,Z3017,Z3017⟩⟩,⟨⟨(R u12 Z519 12),Z4701,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1412,Z5422,Z1412,Z1412⟩,⟨(R u80 Z2480 80),(R (R Z5860 u60 60) u124 124),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3316 u124 124),(R Z6757 u44 44),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z894,Z5133,Z894,Z894⟩,⟨(R u29 Z1567 29),Z5521,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2650 u60 60),Z6092,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3555,(R (R Z7145 u44 44) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R (R Z7570 u88 88) u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z5241,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,Z5643,Z1956,Z1956⟩,⟨(R u103 Z2832 103),Z6386,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4354,(R (R Z7816 u64 64) u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1260 29),Z5335,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2313 109),Z5757,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6604 u44 44) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),Z5069,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),Z5443,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2511 113),Z5962,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R (R Z6821 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z931,Z5159,Z931,Z931⟩,⟨(R (R Z1630 u16 16) u64 64),Z5541,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2680 u124 124),Z6146,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3635,(R Z7235 u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z7336 u44 44) u88 88),(R u1 Z8 1)⟩,⟨Z980,(R (R Z5190 u60 60) u124 124),Z980,Z980⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5575,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2762,(R Z6204 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z180 72),Z4147,(R (R Z7661 u88 88) u104 104),(R u72 Z180 72)⟩,⟨(R Z1143 u88 88),Z5267,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2044,(R (R Z5677 u60 60) u124 124),Z2044,Z2044⟩,⟨(R (R Z2890 u88 88) u104 104),Z6440,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z4463,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R (R Z5370 u60 60) u124 124),Z1350,Z1350⟩,⟨(R Z2381 u106 106),Z5807,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3211,(R Z6648 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z722,Z5098,Z722,Z722⟩,⟨(R u29 Z1501 29),Z5477,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),Z6014,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3460,(R Z6883 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3795,(R Z7489 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨Z999,Z5209,Z999,Z999⟩,⟨(R u99 Z1848 99),Z5597,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2781,Z6256,Z2781,Z2781⟩⟩,⟨⟨Z265,Z4231,(R (R Z7681 u64 64) u88 88),Z265⟩,⟨Z1170,Z5299,Z1170,Z1170⟩,⟨(R (R Z2157 u44 44) u46 46),Z5704,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z2970 u60 60),(R Z6480 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z491,(R (R Z4578 u60 60) u124 124),Z491,Z491⟩,⟨Z1400,(R (R Z5405 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2424 109),(R Z5846 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3293,Z6681,Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5117,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2602 113),Z6062,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R (R Z7021 u44 44) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R (R Z7539 u44 44) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5228 u106 106),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1924,(R (R Z5622 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2817,Z6362,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4302 u60 60) u124 124),(R (R Z7797 u44 44) u104 104),(R u72 Z288 72)⟩,⟨Z1208,Z5318,Z1208,Z1208⟩,⟨(R u99 Z2235 99),Z5739,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3038,Z6554,Z3038,Z3038⟩⟩,⟨⟨Z538,(R (R Z4727 u60 60) u124 124),Z538,Z538⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5430,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2492 49),Z5864,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,(R Z6778 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z907,Z5139,Z907,Z907⟩,⟨(R u93 Z1581 93),Z5526,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2654 u60 60),Z6108,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3589,(R Z7154 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z7576 u88 88),(R u65 Z116 65)⟩,⟨Z1107,Z5245,Z1107,Z1107⟩,⟨Z1969,(R (R Z5647 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2841,(R Z6400 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z329 72),Z4369,(R (R Z7822 u44 44) u64 64),(R u72 Z329 72)⟩,⟨(R u93 Z1286 93),Z5340,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6612 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5074,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1485 93),Z5450,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),Z5978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,(R Z6841 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z936,(R Z5172 u106 106),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5547,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2714 113),Z6154,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3675,(R Z7269 u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R Z7355 u44 44),(R u1 Z16 1)⟩,⟨Z986,Z5194,Z986,Z986⟩,⟨(R u99 Z1800 99),Z5579,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2769,Z6212,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z4167,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),Z5276,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5691 u106 106),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u49 Z2895 49),(R Z6448 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4493,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u92 92),Z5378,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2386 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,(R (R Z6652 u44 44) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),Z5104,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),(R Z5492 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),Z6022,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R Z6951 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R Z7500 u64 64),(R u1 Z38 1)⟩,⟨(R u28 Z1003 28),Z5213,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1858,Z5603,Z1858,Z1858⟩,⟨Z2785,Z6270,Z2785,Z2785⟩⟩,⟨⟨(R Z269 u8 8),Z4247,(R (R Z7687 u64 64) u88 88),(R Z269 u8 8)⟩,⟨Z1190,Z5303,Z1190,Z1190⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R (R Z6490 u64 64) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4662 u60 60) u106 106) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1404,Z5411,Z1404,Z1404⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R Z5851 u60 60) u106 106) u124 124),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3304,Z6690,Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5123,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R u113 Z2612 113),(R Z6074 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3531,(R Z7087 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R Z7543 u104 104),(R u65 Z70 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5232 u60 60) u124 124),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1931,(R Z5634 u106 106),Z1931,Z1931⟩,⟨(R u103 Z2821 103),(R Z6371 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z292,Z4318,(R (R Z7801 u44 44) u104 104),Z292⟩,⟨Z1216,(R (R Z5324 u60 60) u124 124),Z1216,Z1216⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5744 u60 60) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3044,Z6562,Z3044,Z3044⟩⟩,⟨⟨Z555,Z5059,Z555,Z555⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5434,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2499 49),Z5868,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R Z6799 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z922,(R (R Z5145 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1591 93),Z5530,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2667,(R Z6122 u88 88),Z2667,Z2667⟩,⟨Z3613,(R Z7180 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R Z7608 u104 104),(R u65 Z126 65)⟩,⟨Z1116,Z5254,Z1116,Z1116⟩,⟨(R Z1974 u104 104),(R (R Z5651 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2847,Z6412,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z334 72),Z4381,(R (R Z7832 u44 44) u64 64),(R u72 Z334 72)⟩,⟨(R u93 Z1299 93),Z5348,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6620 u104 104),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5081 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5458,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),Z5989,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,(R (R Z6862 u64 64) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z957,(R Z5177 u106 106),Z957,Z957⟩,⟨Z1723,Z5555,Z1723,Z1723⟩,⟨Z2734,(R Z6166 u64 64),Z2734,Z2734⟩,⟨Z3694,(R Z7275 u44 44),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7377 u44 44),(R u65 Z21 65)⟩,⟨(R u28 Z991 28),(R Z5201 u106 106),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z5585 u60 60) u124 124),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2773,Z6224,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4179 u60 60) u124 124),(R (R Z7670 u44 44) u88 88),(R u65 Z227 65)⟩,⟨Z1155,Z5283,Z1155,Z1155⟩,⟨(R u45 Z2084 45),(R (R Z5695 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z460 12),Z4529,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1359 u92 92),(R (R Z5387 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2409 109),(R Z5838 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3245,Z6660,Z3245,Z3245⟩⟩,⟨⟨(R u80 Z757 80),Z5109,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1509 29),Z5497,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2574,Z6030,Z2574,Z2574⟩,⟨Z3491,(R (R Z6975 u44 44) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R Z7506 u88 88),(R u1 Z42 1)⟩,⟨(R u28 Z1007 28),(R (R Z5219 u60 60) u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R Z1870 u104 104),Z5607,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2796,Z6278,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z275 72),Z4262,(R Z7749 u44 44),(R u72 Z275 72)⟩,⟨(R Z1196 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u99 Z2217 99),Z5720,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2999,(R Z6540 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z512,(R (R Z4683 u60 60) u124 124),Z512,Z512⟩,⟨(R Z1408 u92 92),Z5417,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u80 Z2471 80),Z5856,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3311 u124 124),(R Z6724 u44 44),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5127,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5517,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2616 113),Z6082,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3545,(R (R Z7110 u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R Z7547 u44 44),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z5236,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z5639,Z1940,Z1940⟩,⟨Z2828,Z6378,Z2828,Z2828⟩⟩,⟨⟨Z314,Z4330,(R (R Z7807 u64 64) u104 104),Z314⟩,⟨(R Z1226 u8 8),Z5329,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 Z2302 45),(R (R Z5750 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3048 u124 124),(R Z6567 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z5064,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1470 29),Z5439,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R Z5907 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z6810 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z926,(R Z5150 u106 106),Z926,Z926⟩,⟨(R u93 Z1595 93),Z5536,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2676 u124 124),(R Z6138 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3618,(R Z7207 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4131,(R (R Z7617 u44 44) u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1120,Z5258,Z1120,Z1120⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5658,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2856,(R Z6424 u44 44),Z2856,Z2856⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4410 u60 60) u124 124),(R Z7839 u64 64),(R u103 Z345 103)⟩,⟨(R u28 Z1318 28),Z5358,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u109 Z2325 109),(R Z5796 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3197,(R (R Z6628 u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5085 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5463,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),(R Z6000 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3430,(R Z6866 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z962,Z5181,Z962,Z962⟩,⟨Z1737,(R Z5566 u106 106),Z1737,Z1737⟩,⟨Z2749,Z6182,Z2749,Z2749⟩,⟨Z3715,Z7285,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z7320 u88 88),(R u1 Z5 1)⟩,⟨Z971,(R (R Z5187 u60 60) u124 124),Z971,Z971⟩,⟨(R Z1761 u97 97),Z5572,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2755,Z6194,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z173 72),Z4138,(R Z7648 u88 88),(R u72 Z173 72)⟩,⟨Z1139,Z5264,Z1139,Z1139⟩,⟨(R (R u103 Z2027 103) u104 104),Z5668,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2871,Z6434,Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4457 u60 60) u124 124),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1341,Z5367,Z1341,Z1341⟩,⟨(R u109 Z2363 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3207,(R Z6638 u44 44),Z3207,Z3207⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5091,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1498 93),Z5472,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2532 49),Z6008,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3455,(R Z6877 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R Z7394 u64 64),(R u65 Z28 65)⟩,⟨Z996,Z5206,Z996,Z996⟩,⟨Z1837,Z5594,Z1837,Z1837⟩,⟨Z2778,(R Z6248 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z255,Z4207,(R (R Z7677 u64 64) u88 88),Z255⟩,⟨Z1165,(R Z5296 u106 106),Z1165,Z1165⟩,⟨(R (R Z2133 u97 97) u106 106),Z5700,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2952,(R Z6474 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z475 12),Z4546,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u28 Z1370 28),(R Z5401 u106 106),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2421 109),(R Z5843 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,Z6674,Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5114,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1530 93),Z5502,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2586 49),Z6052,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3500,(R Z7011 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R (R Z7511 u64 64) u88 88),(R u65 Z63 65)⟩,⟨Z1025,Z5224,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5618 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2812 u39 39),Z6350,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u72 Z285 72),Z4293,Z7761,(R u72 Z285 72)⟩,⟨Z1203,Z5313,Z1203,Z1203⟩,⟨(R u99 Z2229 99),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3018,Z6548,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4722 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u28 Z1414 28),Z5425,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2482 u104 104),(R (R Z5861 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3317,(R Z6763 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z900,(R (R Z5135 u60 60) u124 124),Z900,Z900⟩,⟨(R u29 Z1568 29),Z5522,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2651,Z6094,Z2651,Z2651⟩,⟨Z3559,(R Z7148 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R (R Z7571 u44 44) u88 88),(R u1 Z102 1)⟩,⟨Z1091,Z5242,Z1091,Z1091⟩,⟨Z1957,(R (R Z5644 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u103 Z2833 103),Z6392,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4357 u60 60) u124 124),(R Z7818 u44 44),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1261 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2314 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6606 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z564,(R (R Z5070 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1476 29),(R Z5447 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2512 113),Z5966,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,(R (R Z6822 u44 44) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z932,Z5161,Z932,Z932⟩,⟨(R u80 Z1642 80),Z5542,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2682 49),Z6148,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3639,(R (R Z7237 u64 64) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R Z7338 u88 88),(R u1 Z11 1)⟩,⟨Z982,(R (R Z5191 u60 60) u124 124),Z982,Z982⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5576,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2763,(R Z6206 u44 44),Z2763,Z2763⟩⟩,⟨⟨Z183,Z4151,(R (R Z7662 u88 88) u104 104),Z183⟩,⟨(R Z1144 u88 88),Z5268,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2047,(R Z5688 u106 106),Z2047,Z2047⟩,⟨(R (R Z2891 u88 88) u104 104),Z6442,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4469,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z5372,Z1352,Z1352⟩,⟨Z2382,(R (R Z5808 u60 60) u124 124),Z2382,Z2382⟩,⟨(R Z3232 u64 64),(R (R Z6649 u44 44) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,(R (R Z5099 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1502 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),Z6016,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3462,(R Z6910 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3797,(R Z7493 u104 104),Z35⟩,⟨(R u28 Z1000 28),Z5210,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u99 Z1852 99),Z5599,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2782,(R Z6262 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z266,Z4235,(R Z7682 u88 88),Z266⟩,⟨Z1172,(R (R Z5300 u60 60) u124 124),Z1172,Z1172⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5705 u60 60) u124 124),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2979,(R Z6484 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z502,(R (R Z4579 u60 60) u124 124),Z502,Z502⟩,⟨Z1401,Z5406,Z1401,Z1401⟩,⟨Z2435,(R (R (R Z5847 u60 60) u106 106) u124 124),Z2435,Z2435⟩,⟨Z3294,Z6682,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5118,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2603 113),Z6064,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3506,Z7029,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,(R Z7540 u104 104),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),Z5229,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1925,Z5623,Z1925,Z1925⟩,⟨Z2818,Z6364,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z289 72),Z4310,(R (R Z7798 u44 44) u104 104),(R u72 Z289 72)⟩,⟨Z1210,(R Z5320 u106 106),Z1210,Z1210⟩,⟨Z2238,(R (R Z5740 u60 60) u124 124),Z2238,Z2238⟩,⟨Z3041,Z6556,Z3041,Z3041⟩⟩,⟨⟨Z550,Z4731,Z550,Z550⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5431,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u49 Z2493 49),Z5865,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3321,Z6793,Z3321,Z3321⟩⟩,⟨⟨Z908,(R Z5141 u106 106),Z908,Z908⟩,⟨(R u93 Z1582 93),Z5527,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2660,Z6114,Z2660,Z2660⟩,⟨Z3591,(R (R Z7157 u44 44) u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R (R Z7577 u64 64) u88 88),(R u65 Z117 65)⟩,⟨Z1108,Z5246,Z1108,Z1108⟩,⟨(R Z1971 u104 104),Z5648,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2843,(R Z6402 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4373,(R Z7825 u44 44),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1287 93),Z5342,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),Z5778,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6614 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5075,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1486 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),Z5980,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3372,(R Z6847 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z941,(R Z5173 u106 106),Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5548 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),Z6156,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3689,(R (R Z7271 u64 64) u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7361 u64 64),(R u1 Z18 1)⟩,⟨Z988,Z5195,Z988,Z988⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5580,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2770,Z6214,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z206 1),Z4171,(R (R Z7667 u44 44) u88 88),(R u1 Z206 1)⟩,⟨Z1148,Z5279,Z1148,Z1148⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5692 u106 106),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u49 Z2908 49),(R Z6454 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4502 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1356 u92 92),(R (R Z5379 u60 60) u124 124),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2394 45),Z5812,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3242,Z6654,Z3242,Z3242⟩⟩,⟨⟨(R Z748 u16 16),Z5105,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5493 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2556 113),Z6024,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3467,(R Z6952 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R Z7502 u88 88),(R u1 Z39 1)⟩,⟨(R u28 Z1004 28),Z5216,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1859,Z5604,Z1859,Z1859⟩,⟨Z2786,Z6272,Z2786,Z2786⟩⟩,⟨⟨(R Z270 u8 8),Z4253,(R (R Z7741 u44 44) u104 104),(R Z270 u8 8)⟩,⟨Z1191,(R (R Z5304 u60 60) u124 124),Z1191,Z1191⟩,⟨(R (R Z2211 u35 35) u44 44),(R (R Z5714 u60 60) u124 124),(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6492 u64 64) u88 88),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4663 u60 60) u106 106) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1405,(R (R Z5412 u60 60) u124 124),Z1405,Z1405⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5852 u106 106),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3305,Z6696,Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5124 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5514 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6076 u44 44),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3536,(R Z7099 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R Z7544 u104 104),(R u65 Z71 65)⟩,⟨Z1042,Z5233,Z1042,Z1042⟩,⟨Z1934,(R (R (R Z5635 u60 60) u106 106) u124 124),Z1934,Z1934⟩,⟨Z2822,(R Z6372 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z293,Z4319,(R (R (R Z7802 u44 44) u64 64) u104 104),Z293⟩,⟨Z1219,Z5326,Z1219,Z1219⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5747 u60 60) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3045,Z6564,Z3045,Z3045⟩⟩,⟨⟨Z556,Z5060,Z556,Z556⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5436 u106 106),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2502 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3331,Z6800,Z3331,Z3331⟩⟩,⟨⟨Z923,Z5146,Z923,Z923⟩,⟨(R u93 Z1592 93),Z5531,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2670,(R Z6124 u88 88),Z2670,Z2670⟩,⟨Z3614,(R Z7181 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4123,(R (R Z7611 u64 64) u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1117,(R (R Z5255 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1975,Z5652,Z1975,Z1975⟩,⟨Z2850,(R Z6418 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4382,Z7833,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1307,(R (R Z5349 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2322 109),Z5785,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6622 u104 104),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5082,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5459,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,(R Z6863 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z958,Z5178,Z958,Z958⟩,⟨Z1733,(R (R Z5556 u60 60) u124 124),Z1733,Z1733⟩,⟨Z2742,Z6170,Z2742,Z2742⟩,⟨Z3696,(R (R Z7277 u44 44) u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R (R Z7382 u44 44) u64 64),(R u65 Z22 65)⟩,⟨Z992,Z5202,Z992,Z992⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2774,Z6238,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z4183,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u65 Z232 65)⟩,⟨Z1156,Z5284,Z1156,Z1156⟩,⟨(R u45 Z2095 45),Z5696,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2933 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,Z4538,Z465,Z465⟩,⟨Z1360,Z5388,Z1360,Z1360⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5839 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3246,Z6664,Z3246,Z3246⟩⟩,⟨⟨(R u80 Z758 80),Z5110,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1510 29),Z5498,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2575,Z6034,Z2575,Z2575⟩,⟨Z3493,(R (R Z6981 u64 64) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R Z7507 u88 88),(R u1 Z43 1)⟩,⟨Z1008,Z5220,Z1008,Z1008⟩,⟨Z1871,(R Z5610 u106 106),Z1871,Z1871⟩,⟨Z2802,Z6280,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z276 72),Z4270,(R Z7750 u44 44),(R u72 Z276 72)⟩,⟨(R Z1197 u88 88),Z5308,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u99 Z2220 99),(R (R Z5722 u60 60) u124 124),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3011,(R Z6541 u44 44),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z513 12),Z4687,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1409 u92 92),Z5418,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2473,(R (R Z5857 u60 60) u124 124),Z2473,Z2473⟩,⟨(R Z3312 u124 124),(R Z6741 u44 44),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5128,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6086,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3546,(R (R Z7111 u44 44) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R (R Z7551 u44 44) u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5237,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R (R Z5640 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u103 Z2829 103),Z6380,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z317,Z4334,(R Z7808 u104 104),Z317⟩,⟨(R Z1227 u8 8),Z5330,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z2303 45),(R (R Z5751 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3049 u124 124),(R (R Z6601 u44 44) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5066 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2507 113),Z5954,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z6811 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z927,Z5151,Z927,Z927⟩,⟨Z1604,Z5537,Z1604,Z1604⟩,⟨Z2677,(R Z6140 u104 104),Z2677,Z2677⟩,⟨Z3619,(R Z7208 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z4133,(R Z7622 u64 64),Z141⟩,⟨Z1121,Z5259,Z1121,Z1121⟩,⟨(R u103 Z2019 103),Z5659,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2859,Z6426,Z2859,Z2859⟩⟩,⟨⟨(R u103 Z346 103),Z4422,Z7844,(R u103 Z346 103)⟩,⟨(R u28 Z1321 28),(R (R Z5360 u60 60) u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2326 109),(R Z5797 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3199,(R Z6630 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5087,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5464,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2528 49),(R Z6001 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,(R Z6867 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z967,Z5182,Z967,Z967⟩,⟨Z1750,(R Z5567 u106 106),Z1750,Z1750⟩,⟨Z2750,Z6184,Z2750,Z2750⟩,⟨Z3716,(R Z7286 u64 64),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R Z7331 u64 64),(R u1 Z6 1)⟩,⟨Z972,Z5188,Z972,Z972⟩,⟨(R (R Z1762 u97 97) u106 106),Z5573,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2756,Z6196,Z2756,Z2756⟩⟩,⟨⟨(R u72 Z174 72),Z4143,(R (R Z7651 u64 64) u88 88),(R u72 Z174 72)⟩,⟨Z1140,(R (R Z5265 u60 60) u124 124),Z1140,Z1140⟩,⟨Z2041,(R (R Z5669 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2877,Z6436,Z2877,Z2877⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4458 u60 60) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1342,Z5368,Z1342,Z1342⟩,⟨(R u109 Z2364 109),Z5805,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3208,(R Z6640 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u80 Z708 80),Z5093,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),(R Z5474 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2549 113),Z6010,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3456,(R Z6880 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R Z7396 u64 64),(R u65 Z29 65)⟩,⟨(R u28 Z997 28),Z5207,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u99 Z1846 99),(R (R Z5595 u60 60) u124 124),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2779,Z6253,Z2779,Z2779⟩⟩,⟨⟨Z256,Z4211,(R Z7678 u88 88),Z256⟩,⟨Z1167,(R Z5297 u106 106),Z1167,Z1167⟩,⟨Z2146,Z5701,Z2146,Z2146⟩,⟨Z2953,(R Z6476 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z476,Z4547,Z476,Z476⟩,⟨Z1376,Z5403,Z1376,Z1376⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3263,Z6676,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5115,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),(R Z6054 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3501,(R Z7016 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3842,(R Z7523 u104 104),(R u65 Z64 65)⟩,⟨Z1031,Z5225,Z1031,Z1031⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5620,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2815,(R Z6354 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z286 72),Z4297,(R Z7762 u64 64),(R u72 Z286 72)⟩,⟨Z1205,Z5314,Z1205,Z1205⟩,⟨(R u99 Z2230 99),(R Z5737 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3023 u60 60),Z6550,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z524,(R (R Z4723 u60 60) u124 124),Z524,Z524⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5426,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2490 49),Z5862,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z6771 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z904,Z5136,Z904,Z904⟩,⟨(R u29 Z1569 29),Z5523,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2652 u60 60),Z6102,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3581,(R (R Z7151 u64 64) u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3878,(R Z7572 u88 88),(R Z113 u35 35)⟩,⟨Z1095,Z5243,Z1095,Z1095⟩,⟨Z1967,Z5645,Z1967,Z1967⟩,⟨Z2835,Z6394,Z2835,Z2835⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4358 u60 60) u124 124),(R Z7819 u44 44),(R (R Z325 u8 8) u39 39)⟩,⟨Z1278,Z5338,Z1278,Z1278⟩,⟨(R u109 Z2315 109),Z5759,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6608 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),Z5071,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1483 29),Z5448,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2514 113),Z5974,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3353,(R Z6823 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z933,(R (R Z5162 u60 60) u124 124),Z933,Z933⟩,⟨(R u80 Z1648 80),(R Z5544 u106 106),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2708 113),Z6150,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3641,(R Z7250 u44 44),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7339 u88 88),(R u1 Z12 1)⟩,⟨Z983,Z5192,Z983,Z983⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5577,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2764,(R Z6208 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z186 72),(R Z4162 u106 106),(R (R Z7663 u88 88) u104 104),(R u72 Z186 72)⟩,⟨(R Z1145 u88 88),Z5273,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2051 u39 39),(R Z5689 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6444,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),Z4470,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5373,Z1353,Z1353⟩,⟨(R u45 Z2383 45),Z5809,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3234 u64 64),(R (R Z6650 u44 44) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z5102,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5488 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2553 113),Z6018,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3463,(R Z6931 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R Z7494 u44 44),(R u1 Z36 1)⟩,⟨Z1001,Z5211,Z1001,Z1001⟩,⟨(R u99 Z1853 99),(R Z5601 u106 106),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2783,(R Z6264 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z267,(R (R Z4242 u60 60) u124 124),(R (R Z7684 u64 64) u88 88),Z267⟩,⟨Z1186,Z5301,Z1186,Z1186⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5706 u60 60) u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2990,(R Z6486 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z506 u76 76),(R Z4595 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1402,(R (R Z5409 u60 60) u124 124),Z1402,Z1402⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z5849 u106 106),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3298,Z6683,Z3298,Z3298⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5121,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5508,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6070 u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3527,(R Z7067 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,(R Z7541 u104 104),(R u65 Z68 65)⟩,⟨(R Z1039 u92 92),Z5230,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1928,(R Z5632 u106 106),Z1928,Z1928⟩,⟨(R u103 Z2819 103),(R Z6369 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z290,Z4314,(R (R Z7799 u44 44) u104 104),Z290⟩,⟨Z1212,Z5321,Z1212,Z1212⟩,⟨Z2273,Z5741,Z2273,Z2273⟩,⟨Z3042,Z6558,Z3042,Z3042⟩⟩,⟨⟨Z551,Z5057,Z551,Z551⟩,⟨(R u28 Z1424 28),Z5432,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2495 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,(R Z6794 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z920,Z5142,Z920,Z920⟩,⟨(R u93 Z1583 93),Z5528,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2661,Z6118,Z2661,Z2661⟩,⟨Z3594,Z7165,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3882,(R Z7590 u44 44),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1111,Z5247,Z1111,Z1111⟩,⟨(R Z1972 u104 104),Z5649,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2844,(R Z6404 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z332 72),Z4374,(R (R Z7826 u44 44) u64 64),(R u72 Z332 72)⟩,⟨(R u93 Z1292 93),(R Z5345 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,(R Z6616 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5076,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5982 u88 88),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3373,(R (R Z6856 u44 44) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z953,(R Z5174 u106 106),Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5549,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),Z6162,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3690,(R Z7272 u44 44),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R (R Z7370 u44 44) u104 104),(R u65 Z19 65)⟩,⟨Z989,Z5196,Z989,Z989⟩,⟨(R u103 (R u99 Z1809 99) 103),(R (R Z5581 u60 60) u124 124),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2771,Z6216,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z4175,(R (R Z7668 u44 44) u88 88),(R u65 Z221 65)⟩,⟨Z1151,Z5280,Z1151,Z1151⟩,⟨(R Z2056 u8 8),Z5693,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2921 113),(R Z6456 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,Z4507,Z455,Z455⟩,⟨(R Z1357 u92 92),Z5385,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2395 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3243,Z6656,Z3243,Z3243⟩⟩,⟨⟨(R u80 Z755 80),Z5106,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),Z5495,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2557 113),(R Z6026 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,(R Z6958 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R (R Z7504 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z1005,Z5217,Z1005,Z1005⟩,⟨Z1860,(R (R Z5605 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2787,Z6274,Z2787,Z2787⟩⟩,⟨⟨(R Z271 u8 8),Z4254,(R (R Z7747 u64 64) u104 104),(R Z271 u8 8)⟩,⟨Z1193,Z5305,Z1193,Z1193⟩,⟨(R Z2212 u44 44),(R Z5718 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6537 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4669 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1406,(R (R Z5415 u60 60) u124 124),Z1406,Z1406⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5853,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3306,(R Z6708 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5125,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1555 29),Z5515,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),Z6078,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3538,(R Z7100 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R (R Z7545 u64 64) u104 104),Z87⟩,⟨(R u29 Z1044 29),Z5234,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z5637 u106 106),Z1936,Z1936⟩,⟨(R u103 Z2823 103),(R Z6374 u44 44),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z298,Z4321,(R Z7803 u104 104),Z298⟩,⟨(R Z1222 u8 8),Z5327,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5748,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),(R Z6565 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z557,Z5061,Z557,Z557⟩,⟨(R (R u28 Z1435 28) u60 60),Z5437,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u49 Z2503 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3333,(R Z6805 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z924,Z5147,Z924,Z924⟩,⟨(R u93 Z1593 93),Z5533,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2673,Z6130,Z2673,Z2673⟩,⟨Z3615,(R Z7187 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R Z7612 u44 44),(R u65 Z128 65)⟩,⟨Z1118,Z5256,Z1118,Z1118⟩,⟨(R Z1976 u104 104),(R Z5656 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2852,(R Z6420 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4386,Z7835,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u28 Z1309 28),Z5351,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2323 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3183 u46 46),(R Z6624 u104 104),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5083,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5460,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),Z5992,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,(R Z6864 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z959,Z5179,Z959,Z959⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨Z2743,Z6178,Z2743,Z2743⟩,⟨Z3708,Z7280,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R Z7387 u64 64),(R u65 Z24 65)⟩,⟨Z993,Z5203,Z993,Z993⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨Z2775,Z6242,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z4187,(R Z7673 u88 88),(R u65 Z233 65)⟩,⟨Z1158,(R Z5292 u106 106),Z1158,Z1158⟩,⟨(R u109 Z2121 109),Z5697,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4541 u60 60) u124 124),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u28 Z1363 28),(R Z5397 u106 106),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u109 Z2411 109),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z6668,Z3258,Z3258⟩⟩,⟨⟨Z776,Z5111,Z776,Z776⟩,⟨(R u93 Z1527 93),Z5499,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2576 49),Z6038,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3495,(R Z6994 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7508 u88 88),(R u1 Z44 1)⟩,⟨(R u28 Z1009 28),Z5221,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5611,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2805,Z6288,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z277 72),Z4274,(R Z7751 u44 44),(R u72 Z277 72)⟩,⟨(R Z1198 u88 88),(R (R Z5310 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u99 Z2223 99),Z5724,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3012,(R Z6542 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4697 u60 60) u124 124),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1410 u92 92),Z5419,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2474 80),Z5858,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3313 u124 124),(R Z6747 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5129,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),Z5519,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2628,Z6088,Z2628,Z2628⟩,⟨Z3547,(R (R Z7117 u64 64) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R Z7556 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5238,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u46 46),Z5641,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u103 Z2830 103),Z6382,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4342 u106 106),(R Z7810 u104 104),(R Z321 u8 8)⟩,⟨Z1254,Z5331,Z1254,Z1254⟩,⟨(R u45 Z2306 45),Z5752,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3050 u124 124),(R (R Z6602 u44 44) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z5067,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1472 29),Z5441,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2508 113),Z5956,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3340,Z6812,Z3340,Z3340⟩⟩,⟨⟨Z928,(R (R Z5154 u60 60) u124 124),Z928,Z928⟩,⟨Z1606,(R (R Z5539 u60 60) u124 124),Z1606,Z1606⟩,⟨(R Z2678 u124 124),(R Z6142 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3620,(R (R Z7231 u44 44) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4134,Z7625,(R u12 Z150 12)⟩,⟨Z1127,(R Z5261 u106 106),Z1127,Z1127⟩,⟨(R u103 (R u99 Z2020 99) 103),(R (R Z5660 u60 60) u124 124),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2864 u64 64),Z6428,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4426,Z7846,(R u72 Z380 72)⟩,⟨(R u28 Z1322 28),Z5361,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2328 109),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3201,(R Z6632 u44 44),Z3201,Z3201⟩⟩,⟨⟨Z671,Z5088,Z671,Z671⟩,⟨(R u93 Z1495 93),Z5467,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),(R Z6002 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3451,(R (R Z6868 u44 44) u64 64),Z3451,Z3451⟩⟩,⟨⟨Z968,Z5183,Z968,Z968⟩,⟨Z1751,(R (R (R Z5569 u60 60) u106 106) u124 124),Z1751,Z1751⟩,⟨Z2751,(R Z6186 u88 88),Z2751,Z2751⟩,⟨Z3718,(R Z7308 u88 88),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37382 ok37382)
