import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s19673 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 6420169582758764707864) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101716168335525) (lf 12349300792) (lf 101716168335525) (lf 101716168335525)) (lf 1044949476249731208) (lf 974935)) (node (node (lf 11476787339) (lf 6715389548831227346974) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 6125057697579801018376) (lf 12282405043) (lf 12282405043)) (lf 12544308438262509879316) (lf 3359007)) (node (node (lf 7822230220957683957892) (lf 7822239238048180518958) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 1153055657374416952) (lf 3825639465) (lf 3825639465)) (lf 16980353229) (lf 3440993)) (node (node (lf 846763051944411276) (lf 1130517865209397262) (lf 846763051944411276) (lf 846763051944411276)) (lf 532543) (lf 1908841) (lf 94568603549726))) (node (node (node (lf 2483200005) (lf 7527055291976643887128) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 16845946950) (lf 11611234443) (lf 11611234443)) (lf 100344827939109294114947084) (lf 2072827)) (node (node (lf 918828892453707914) (lf 7527136360068471586846) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101716973740181) (lf 1153051256509267982) (lf 101716973740181) (lf 101716973740181)) (lf 135804116164807) (lf 3375413)) (node (node (lf 100615582834823) (lf 7822284278442500816950) (lf 100615582834823) (lf 100615582834823)) (lf 864792845495992472) (lf 140752589668560) (lf 3252619)) (node (node (lf 35736342749213) (lf 1130534358286712852) (lf 35736342749213) (lf 35736342749213)) (lf 11806208975238779568160) (lf 13429788191944845590604) (lf 100067101294636))) (node (node (node (lf 1543626759) (lf 7526983236581629083676) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125901) (lf 1130538760359821392) (lf 130303739125901) (lf 130303739125901)) (lf 5436432455) (lf 210014640652350)) (node (node (lf 12013707411) (lf 7084369471799921393704) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 12348489760) (lf 31339772698647) (lf 31339772698647)) (lf 1810643) (lf 3473729)) (node (node (lf 1253401) (lf 1130511267736879112) (lf 1253401) (lf 1253401)) (lf 2056383) (lf 7852564549) (lf 3383707)) (node (node (lf 99517145063557) (lf 2056224) (lf 99517145063557) (lf 99517145063557)) (lf 117111478853765) (lf 131407344877742) (lf 105565196386356))) (node (node (node (lf 9740205143286557491204) (lf 7822239228152575868956) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226791) (lf 140754334580840) (lf 12819226791) (lf 12819226791)) (lf 15034097868) (lf 3383707)) (node (node (lf 99516339626131) (lf 7084333445201925619756) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 91270471270436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321741) (lf 3342675)) (node (node (lf 84122707067016) (lf 16845471756) (lf 84122707067016) (lf 84122707067016)) (lf 8389107757) (lf 7047274535) (lf 123155503644696)) (node (node (lf 819750800968704134) (lf 828753601303609382) (lf 819750800968704134) (lf 819750800968704134)) (lf 57729796874309) (lf 7852433461) (lf 1572928)))) (node (node (node (node (lf 1138823) (lf 8264843990133075312664) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 1130537659237564472) (lf 101716168335497) (lf 101716168335497)) (lf 128656552321162) (lf 135805189939383)) (node (node (lf 24740957888523) (lf 94568603549726) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308953267) (lf 6789149491433807593480) (lf 16308953267) (lf 16308953267)) (lf 134705007206597) (lf 3490079)) (node (node (lf 30238650343447) (lf 7822284274044454305838) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 134155988795496) (lf 3825541145) (lf 3825541145)) (lf 15101321375) (lf 3162467)) (node (node (lf 8117414155484147122316) (lf 1130531059349127182) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228243487) (lf 128108541542568) (lf 112160789856286))) (node (node (node (lf 10000343173) (lf 7822284261949826400280) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1071965573368102982) (lf 1417261) (lf 1417261)) (lf 130305886871693) (lf 1711436585663037532)) (node (node (lf 25840603750407) (lf 9298023791147809767454) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973625493) (lf 135249997512726) (lf 101716973625493) (lf 101716973625493)) (lf 135804116066455) (lf 3359031)) (node (node (lf 118208171532435) (lf 9298113881832055013440) (lf 118208171532435) (lf 118208171532435)) (lf 499755) (lf 1925349) (lf 3449251)) (node (node (lf 53330676293663) (lf 10403102742) (lf 53330676293663) (lf 53330676293663)) (lf 17248559295) (lf 139104127590605) (lf 1409068))) (node (node (node (lf 10134560903) (lf 9297870667660967264284) (lf 10134560903) (lf 10134560903)) (node (lf 12684992653) (lf 16846258284) (lf 12684992653) (lf 12684992653)) (lf 7449698375) (lf 141304157438144)) (node (node (lf 1220629) (lf 7822320299542938452008) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 13959299104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1827027) (lf 3178821)) (node (node (lf 18143619768329) (lf 16845438984) (lf 18143619768329) (lf 18143619768329)) (lf 1400987) (lf 16443580645) (lf 3506559)) (node (node (lf 1026915284316102788) (lf 17181138976) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1026937276696404100) (lf 131407344877742) (lf 1474612))) (node (node (node (lf 110511187370119) (lf 7822284264148849655836) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 1108016360619688046) (lf 131403384938639) (lf 131403384938639)) (lf 5704933395) (lf 3326217)) (node (node (lf 99516339658901) (lf 7084369473998944649260) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 108862657576996) (lf 1515577) (lf 1515577)) (lf 8389369941) (lf 3490133)) (node (node (lf 101165338624136) (lf 1130537656284774412) (lf 101165338624136) (lf 101165338624136)) (lf 12953559197) (lf 7986798631) (lf 92369446043676)) (node (node (lf 1384489) (lf 1130512369261789222) (lf 1384489) (lf 1384489)) (lf 110514274869385) (lf 139104664461525) (lf 123158993305676)))) (node (node (node (node (lf 1089541) (lf 7526983234382605828120) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 13154607172) (lf 101716168319113) (lf 101716168319113)) (lf 59928551710789) (lf 135805122822326)) (node (node (lf 9887797121270128132100) (lf 7527055295275178770462) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 8560117987306438590472) (lf 31339638464533) (lf 31339638464533)) (lf 1098999269653364884) (lf 3162407)) (node (node (lf 47832447049751) (lf 9298077843139431333934) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 17181818990) (lf 106115288719529) (lf 106115288719529)) (lf 193520556802128) (lf 3178857)) (node (node (lf 10551816850933027127310) (lf 1130494775867523092) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12953575599) (lf 128108407095464) (lf 138549069316126))) (node (node (node (lf 11074117765) (lf 7822338305145354944536) (lf 11074117765) (lf 11074117765)) (node (lf 11068316684945203691532) (lf 140754334302278) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 130306960629957) (lf 141304224719085)) (node (node (lf 783713206178758790) (lf 138549069316126) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 747687700647411744) (lf 134702322458773) (lf 134702322458773)) (lf 1108003719927611542) (lf 3391803)) (node (node (lf 118209782210711) (lf 123158993305676) (lf 118209782210711) (lf 118209782210711)) (lf 11584834534455200006170) (lf 1990891) (lf 3375485)) (node (node (lf 53330676293657) (lf 1071941933532561430) (lf 53330676293657) (lf 53330676293657)) (lf 46734412161093) (lf 1135037413930598572) (lf 105564793733166))) (node (node (node (lf 11208351879) (lf 7895981168451274506268) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 16846323828) (lf 1433647) (lf 1433647)) (lf 1504262754050555918) (lf 3260675)) (node (node (lf 29138736029701) (lf 7896125290236420390952) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107859607) (lf 15570108448) (lf 101717107859607) (lf 101717107859607)) (lf 1728715) (lf 3342661)) (node (node (lf 31337759285257) (lf 140754333794312) (lf 31337759285257) (lf 31337759285257)) (lf 4362575925) (lf 15906676933) (lf 92369177608216)) (node (node (lf 10847144907794660253702) (lf 828752501791981604) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 118210990497927) (lf 16443662515) (lf 116560447045686))) (node (node (node (lf 900803497552822404) (lf 7822338307344378200092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953444521) (lf 140754334695542) (lf 12953444521) (lf 12953444521)) (lf 14295916691) (lf 3277079)) (node (node (lf 117110136316053) (lf 7896071249239915102252) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655861) (lf 1153056755543883812) (lf 3825655861) (lf 3825655861)) (lf 8389369885) (lf 3490135)) (node (node (lf 1302683) (lf 85221680873486) (lf 1302683) (lf 1302683)) (lf 16980091061) (lf 15638257863) (lf 100066027552796)) (node (node (lf 31338833174537) (lf 16845684774) (lf 31338833174537) (lf 31338833174537)) (lf 114912455598217) (lf 1135041812513980596) (lf 1736788)))) (node (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (node (lf 15637749897) (lf 1130534361507938372) (lf 15637749897) (lf 15637749897)) (lf 59928820162573) (lf 7852597305)) (node (node (lf 112710479093893) (lf 7084369466302363254814) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 9529720846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1761367) (lf 3440941)) (node (node (lf 118207768879251) (lf 8265096207105371308084) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 1153055660864077932) (lf 106115288703129) (lf 106115288703129)) (lf 193520556703776) (lf 3244397)) (node (node (lf 999903581552459926) (lf 1130517865612050452) (lf 999903581552459926) (lf 999903581552459926)) (lf 12819226783) (lf 9224444023324234301610) (lf 1376296))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 1130533262801600592) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8707800064226900869260) (lf 25636552814)) (node (node (lf 95668115988614) (lf 9297933724652820332584) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 828753594659684384) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761931) (lf 3350935)) (node (node (lf 7896026205551489900690) (lf 1130481580922486792) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 2056381) (lf 7047258149) (lf 3473789)) (node (node (lf 55528894341157) (lf 101165472088096) (lf 55528894341157) (lf 55528894341157)) (lf 11953940565911115726917) (lf 1957999) (lf 123156980039726))) (node (node (node (lf 13356032135) (lf 7084333436405832597532) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1071984265065775208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53331750395977) (lf 3449251)) (node (node (lf 83418980840614172431630340) (lf 116559507521576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 16509747232) (lf 105015642742935) (lf 105015642742935)) (lf 1663131) (lf 3457357)) (node (node (lf 84122774184073) (lf 1130511268005314572) (lf 84122774184073) (lf 84122774184073)) (lf 4094074925) (lf 15369543845) (lf 100065759117336)) (node (node (lf 100616656707719) (lf 11007123492) (lf 100616656707719) (lf 100616656707719)) (lf 1646665) (lf 8389566579) (lf 109964048269376))) (node (node (node (lf 1006739467) (lf 6715371534432717832222) (lf 1006739467) (lf 1006739467)) (node (lf 12886327464) (lf 828737101985218568) (lf 12886327464) (lf 12886327464)) (lf 1744981) (lf 3391773)) (node (node (lf 117110136283269) (lf 9298113870836938735660) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655849) (lf 127555697705016) (lf 3825655849) (lf 3825655849)) (lf 15101304989) (lf 3473755)) (node (node (lf 85837127663781805736280084) (lf 1130511268139532302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564735) (lf 16040911015) (lf 123155772080156)) (node (node (lf 57728185999397) (lf 1130537658029604902) (lf 57728185999397) (lf 57728185999397)) (lf 936859236700815496) (lf 2023543) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 6641530511643681980440) (lf 1106053) (lf 1106053)) (node (lf 12416524455) (lf 16845832248) (lf 12416524455) (lf 12416524455)) (lf 630859) (lf 974903)) (node (node (lf 13624270987) (lf 7084324430306089467934) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 6789140484234552836104) (lf 12148170899) (lf 12148170899)) (lf 12544308434414017740820) (lf 3408159)) (node (node (lf 1237015) (lf 7896026214343152943150) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 130855172161606) (lf 3825639449) (lf 3825639449)) (lf 14832738461) (lf 3490145)) (node (node (lf 990878240020267148) (lf 10403037198) (lf 990878240020267148) (lf 990878240020267148)) (lf 4228309039) (lf 7047028777) (lf 95668115193886))) (node (node (node (lf 4630683653) (lf 7822203197156533583896) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 1044943975603830854) (lf 11745452171) (lf 11745452171)) (lf 114912724082885) (lf 2056435)) (node (node (lf 918828892453707908) (lf 7822284265248361283614) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517816152213) (lf 9932374036) (lf 99517816152213) (lf 99517816152213)) (lf 118211661586583) (lf 3391797)) (node (node (lf 118207768879239) (lf 9298023804341949300790) (lf 118207768879239) (lf 118207768879239)) (lf 864792845495894168) (lf 140752589652176) (lf 3375481)) (node (node (lf 53328528793629) (lf 1130537656821645332) (lf 53328528793629) (lf 53328528793629)) (lf 1441187619047702560) (lf 13429720636300764741676) (lf 105564659515436))) (node (node (node (lf 2617434119) (lf 7822131141761518780444) (lf 2617434119) (lf 2617434119)) (node (lf 12684992677) (lf 15570526312) (lf 12684992677) (lf 12684992677)) (lf 7449747527) (lf 141304224555201)) (node (node (lf 12013723795) (lf 7527091329569755938856) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 1044936275599491104) (lf 65424767508519) (lf 65424767508519)) (lf 1810635) (lf 3506497)) (node (node (lf 18143619768341) (lf 1130512367248523272) (lf 18143619768341) (lf 18143619768341)) (lf 1466539) (lf 7852564517) (lf 3408255)) (node (node (lf 99517413499013) (lf 127553751547936) (lf 99517413499013) (lf 99517413499013)) (lf 117111747289221) (lf 131407344877742) (lf 112162266251316))) (node (node (node (lf 9740205152082650513412) (lf 9297978754052024352796) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745419407) (lf 1130534364192292972) (lf 11745419407) (lf 11745419407)) (lf 15034097864) (lf 3178761)) (node (node (lf 117108525670547) (lf 9297942734051098345516) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 8560036937906308562980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389402717) (lf 3375445)) (node (node (lf 101165338640532) (lf 1130531059214909452) (lf 101165338640532) (lf 101165338640532)) (lf 8389107741) (lf 7986864231) (lf 1245208)) (node (node (lf 1035927981531660455) (lf 1130504672680280102) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 57729259970569) (lf 68727329169461) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 6420178589958019465240) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 140754334187576) (lf 12416524453) (lf 12416524453)) (lf 1679437) (lf 135805928259798)) (node (node (lf 42333143932939) (lf 9297933719155262193694) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089971177462849682) (lf 91268592222216) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 134704470204565) (lf 3178789)) (node (node (lf 47830836387863) (lf 105564793733166) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 135255500439656) (lf 106115288719541) (lf 106115288719541)) (lf 14967038111) (lf 3195235)) (node (node (lf 1302559) (lf 1130533258372415502) (lf 1302559) (lf 1302559)) (lf 516143) (lf 1049465172316979368) (lf 116558836432926))) (node (node (node (lf 11074084997) (lf 7896071238244798824472) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 1130534361642156102) (lf 59926403964965) (lf 59926403964965)) (lf 130306155323589) (lf 1711436585663037500)) (node (node (lf 3154370575) (lf 116558836432926) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 1153051257046138902) (lf 134702591025317) (lf 134702591025317)) (lf 1108007568553951430) (lf 3424567)) (node (node (lf 118209782145171) (lf 112163608428616) (lf 118209782145171) (lf 118209782145171)) (lf 499739) (lf 1990885) (lf 3539321)) (node (node (lf 35736342732825) (lf 16845553686) (lf 35736342732825) (lf 35736342732825)) (lf 17248559293) (lf 139104127590573) (lf 138550008840236))) (node (node (node (lf 11208302727) (lf 6715389547731715719196) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 15973179502) (lf 15906218125) (lf 15906218125)) (lf 7449665551) (lf 17248813248)) (node (node (lf 46731190509587) (lf 109962437656616) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 1044949469739221024) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1827019) (lf 3195205)) (node (node (lf 31338296188951) (lf 1130531058946473992) (lf 31338296188951) (lf 31338296188951)) (lf 2056363) (lf 15638241477) (lf 3539327)) (node (node (lf 1026919682362613892) (lf 17181925408) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1026937276964839556) (lf 7986913395) (lf 138550545711156))) (node (node (node (lf 110511187370117) (lf 7896071240443822080028) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 140754334629998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12470512451469814947858) (lf 3244301)) (node (node (lf 117108525703317) (lf 100067101294636) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558581) (lf 114360215797796) (lf 35737953558581) (lf 35737953558581)) (lf 6241820701) (lf 3359063)) (node (node (lf 237595) (lf 1130538755796418572) (lf 237595) (lf 237595)) (lf 16980123837) (lf 6912794663) (lf 94568469331996)) (node (node (lf 31338833174565) (lf 936839992360697894) (lf 31338833174565) (lf 31338833174565)) (lf 114912455614601) (lf 139104664461493) (lf 1671244)))) (node (node (node (node (lf 872488965) (lf 8264852997332330070040) (lf 872488965) (lf 872488965)) (node (lf 128105521160357) (lf 16845930564) (lf 128105521160357) (lf 128105521160357)) (lf 59928551710733) (lf 7986913385)) (node (node (lf 95118293049483) (lf 7822203200455068467230) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 8781478916191355863048) (lf 64325255864357) (lf 64325255864357)) (lf 1098995421161226388) (lf 3211559)) (node (node (lf 84023517546404981246148614) (lf 7379517383576880857140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 135256305746036) (lf 106115288719513) (lf 106115288719513)) (lf 1585320401323032608) (lf 3211625)) (node (node (lf 10551816850382935736334) (lf 1130504671472320532) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12953575583) (lf 7449976939) (lf 100066832859176))) (node (node (node (lf 13221601413) (lf 112160387203096) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 16846028880) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 130305886822541) (lf 9445872513900345000124)) (node (node (lf 86871016292486) (lf 6641602578033813061672) (lf 86871016292486) (lf 86871016292486)) (node (lf 6936804533563976614036) (lf 828752495148040224) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568553853078) (lf 3440955)) (node (node (lf 118209782145159) (lf 9298167936022699835476) (lf 118209782145159) (lf 118209782145159)) (lf 1564861) (lf 133056612319460) (lf 3391869)) (node (node (lf 1351717) (lf 140747891458070) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 1067481769849749676) (lf 112161863598126))) (node (node (node (lf 13355835527) (lf 8264916049926136627228) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 16846340214) (lf 61026049810447) (lf 61026049810447)) (lf 1712209) (lf 3293443)) (node (node (lf 46732801155093) (lf 112161460944936) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 15838576672) (lf 135802102669479) (lf 135802102669479)) (lf 2056403) (lf 3162439)) (node (node (lf 31338296188937) (lf 1130484879725854732) (lf 31338296188937) (lf 31338296188937)) (lf 4362575917) (lf 15906676901) (lf 94568200896536)) (node (node (lf 10847144912192706764806) (lf 1130504672546062372) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 126457260597382) (lf 16577880275) (lf 123157516910646))) (node (node (node (lf 900812293645844612) (lf 7896161312436369653788) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953428137) (lf 8781325793804024987656) (lf 12953428137) (lf 12953428137)) (lf 16309215443) (lf 3424537)) (node (node (lf 99516339626117) (lf 8265006130714777223212) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558569) (lf 101166210285606) (lf 35737953558569) (lf 35737953558569)) (lf 15101305045) (lf 3359067)) (node (node (lf 1269907) (lf 738675560569667598) (lf 1269907) (lf 1269907)) (lf 12684992669) (lf 15638257831) (lf 105563585773596)) (node (node (lf 57728185999399) (lf 1044926383417786406) (lf 57728185999399) (lf 57728185999399)) (lf 128106595131529) (lf 1135041812513849524) (lf 138552693194836)))) (node (node (node (node (lf 1409392645) (lf 6641611576436974796824) (lf 1409392645) (lf 1409392645)) (node (lf 8560118005452542083208) (lf 1130537660042870852) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 59928551661581) (lf 206716105818216)) (node (node (lf 112711552966797) (lf 7896026205547059920926) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 90169483231246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426780905495) (lf 3457325)) (node (node (lf 87421443301511) (lf 9298113875234985246772) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973658265) (lf 1153056760912593012) (lf 101716973658265) (lf 101716973658265)) (lf 141302345490641) (lf 3309933)) (node (node (lf 999903581552459918) (lf 10403086356) (lf 999903581552459918) (lf 999903581552459918)) (lf 1581121) (lf 1941613) (lf 138549740404776))) (node (node (node (lf 1006706695) (lf 6346391615862070296604) (lf 1006706695) (lf 1006706695)) (node (lf 11611234469) (lf 1071971070926241872) (lf 11611234469) (lf 11611234469)) (lf 8707854109071898132620) (lf 210014640652350)) (node (node (lf 783713206178758790) (lf 6715425583125804515368) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 11140382752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 680011) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 1130484879457419272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1564851) (lf 7852630117) (lf 3506557)) (node (node (lf 10773348923201055662084) (lf 138001057775648) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 11953940561512800755716) (lf 909419) (lf 1425454))) (node (node (node (lf 7305658333200028598407) (lf 7822203199355556839452) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 1130534363923857512) (lf 11745452199) (lf 11745452199)) (lf 123709085556937) (lf 3482023)) (node (node (lf 86321931657363) (lf 9298113868637915480104) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 2097184) (lf 135801968320663) (lf 135801968320663)) (lf 9224371956932425629850) (lf 3490125)) (node (node (lf 101715094462601) (lf 1130512367516958732) (lf 101715094462601) (lf 101715094462601)) (lf 4094074909) (lf 1892455) (lf 105563317338136)) (node (node (lf 100617059360903) (lf 16845668388) (lf 100617059360903) (lf 100617059360903)) (lf 57729259987013) (lf 7852679253) (lf 112163071557696))) (node (node (node (lf 9597722763) (lf 7084306415907579953182) (lf 9597722763) (lf 9597722763)) (node (lf 12886311080) (lf 936823494652723208) (lf 12886311080) (lf 12886311080)) (lf 64327135043605) (lf 3440925)) (node (node (lf 6641530511650192507012) (lf 123156845821996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825655833) (lf 134152767569976) (lf 3825655833) (lf 3825655833)) (lf 14832804045) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 891797947900542990) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4362592311) (lf 16577781959) (lf 1277980)) (node (node (lf 57727112224777) (lf 1130511270958104632) (lf 57727112224777) (lf 57727112224777)) (lf 8560226109437932765320) (lf 974963) (lf 2064508))))) (node (node (node (node (node (lf 1138821) (lf 7084252369413516525592) (lf 1138821) (lf 1138821)) (node (lf 11342766217) (lf 1130531062167699512) (lf 11342766217) (lf 11342766217)) (lf 15772262603) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 7822194193255813709854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 90169080578056) (lf 16308936883) (lf 16308936883)) (lf 12544308438262509764628) (lf 3440927)) (node (node (lf 17044108140563) (lf 100067235512366) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543145) (lf 135253889826896) (lf 4362543145) (lf 4362543145)) (lf 16980353181) (lf 3514795)) (node (node (lf 990895282651873428) (lf 16845488142) (lf 990895282651873428) (lf 990895282651873428)) (lf 4228309023) (lf 13282128667113555558440) (lf 98966650126366))) (node (node (node (lf 4630814725) (lf 9297942723055982067736) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 1130531063107223622) (lf 15772016811) (lf 15772016811)) (lf 114912724082829) (lf 2056427)) (node (node (lf 1171471) (lf 8265006123018195828766) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 8781478923887937257494) (lf 134702322573461) (lf 134702322573461)) (lf 135804653068487) (lf 3424565)) (node (node (lf 118209782161559) (lf 9298077853035035983936) (lf 118209782161559) (lf 118209782161559)) (lf 516157) (lf 1594336947366314084) (lf 3408249)) (node (node (lf 35736342749209) (lf 747682760361295894) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047669792) (lf 139104127639757) (lf 112161729380396))) (node (node (node (lf 4765048839) (lf 8264852999531353325596) (lf 4765048839) (lf 4765048839)) (node (lf 11611185293) (lf 16846225512) (lf 11611185293) (lf 11611185293)) (lf 5436399631) (lf 17249042656)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 140749836845088) (lf 65424767508503) (lf 65424767508503)) (lf 2056413) (lf 3522881)) (node (node (lf 13745439023113) (lf 1130517864806744072) (lf 13745439023113) (lf 13745439023113)) (lf 1466523) (lf 6778560549) (lf 3441023)) (node (node (lf 810742502202318980) (lf 138004279394336) (lf 810742502202318980) (lf 810742502202318980)) (lf 1026937276964864197) (lf 16040935598) (lf 116560312827956))) (node (node (node (lf 79791760605869319544422404) (lf 7379562406379015110684) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452263) (lf 1130537662727225452) (lf 16040452263) (lf 16040452263)) (lf 1728595) (lf 3211529)) (node (node (lf 117110136283283) (lf 7084360466799689891884) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 101166076067876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321693) (lf 3391829)) (node (node (lf 828746454143238280) (lf 1130533258238197772) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953559221) (lf 7449927751) (lf 138548666662936)) (node (node (lf 1035923583082487942) (lf 1130511269750145062) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 57729796874249) (lf 139104664576213) (lf 1638472)))) (node (node (node (node (lf 1204363) (lf 6641539518842936737816) (lf 1204363) (lf 1204363)) (node (lf 11342749833) (lf 1130512371275055172) (lf 11342749833) (lf 11342749833)) (lf 44535388921925) (lf 135805928259766)) (node (node (lf 24740957888517) (lf 6715398556030482104350) (lf 24740957888517) (lf 24740957888517)) (node (lf 1482805) (lf 8560036922513145774088) (lf 1482805) (lf 1482805)) (lf 1098999269653364932) (lf 3195173)) (node (node (lf 47832447000599) (lf 9298023799943902789678) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974313) (lf 135255768875116) (lf 101717107974313) (lf 101717107974313)) (lf 123160269340830) (lf 3260771)) (node (node (lf 18144022421519) (lf 1071941932995690510) (lf 18144022421519) (lf 18144022421519)) (lf 516127) (lf 1049465172316979368) (lf 123155906297886))) (node (node (node (lf 13221568645) (lf 8265006119719660945432) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 1130537660177088582) (lf 59926403964941) (lf 59926403964941)) (lf 114912724033677) (lf 1711436585662906428)) (node (node (lf 96217938911371) (lf 9298113863140357341214) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 1153055655092715542) (lf 134702591025301) (lf 134702591025301)) (lf 999917328870719638) (lf 3522871)) (node (node (lf 100615985488007) (lf 116561923440716) (lf 100615985488007) (lf 100615985488007)) (lf 516123) (lf 1925351) (lf 3187075)) (node (node (lf 53328528777241) (lf 1044920335768289302) (lf 53328528777241) (lf 53328528777241)) (lf 17248559289) (lf 139104127393965) (lf 98967723868206))) (node (node (node (lf 13355786375) (lf 7084324429206577840156) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 16846274670) (lf 130303739076749) (lf 130303739076749)) (lf 1504246260973486094) (lf 3162371)) (node (node (lf 29139004497941) (lf 9298059825442386935848) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 1098992666072973344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056415) (lf 3227973)) (node (node (lf 31337759301641) (lf 1130534357481406472) (lf 31337759301641) (lf 31337759301641)) (lf 2056347) (lf 15638241445) (lf 85772107743256)) (node (node (lf 1026919682631049348) (lf 747687708499165220) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1630279) (lf 16577896691) (lf 105565330604086))) (node (node (node (lf 110512261243017) (lf 8265006121918684200988) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745468585) (lf 1108019656671526939) (lf 11745468585) (lf 11745468585)) (lf 14430150867) (lf 3178773)) (node (node (lf 99516071190661) (lf 9297978762848117375020) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813353) (lf 130852890460196) (lf 31339772813353) (lf 31339772813353)) (lf 8389369933) (lf 3408215)) (node (node (lf 253979) (lf 140754333827084) (lf 253979) (lf 253979)) (lf 12685058221) (lf 16040927463) (lf 95667980976156)) (node (node (lf 22542605918217) (lf 1130517866820010022) (lf 22542605918217) (lf 22542605918217)) (lf 128106595147913) (lf 139104664330421) (lf 138552156323916)))) (node (node (node (node (lf 1409359877) (lf 6420241640352802766872) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 1130531062973005892) (lf 128104447385737) (lf 128104447385737)) (lf 59928820162629) (lf 7986913337)) (node (node (lf 112710479093899) (lf 95668115193886) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 114358605185036) (lf 64325255864341) (lf 64325255864341)) (lf 9003002017000365523092) (lf 3309863)) (node (node (lf 87421443301523) (lf 7822284277342989189172) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107875993) (lf 17181868148) (lf 101717107875993) (lf 101717107875993)) (lf 193520556802080) (lf 3309929)) (node (node (lf 855771350710796430) (lf 1130511268542185492) (lf 855771350710796430) (lf 855771350710796430)) (lf 12819292335) (lf 15906726091) (lf 105564391079976))) (node (node (node (lf 11074183301) (lf 9298077831044803428376) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 1044949473161969744) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8707854109071898132676) (lf 9445872513899808129212)) (node (node (lf 95667109314694) (lf 7379472340983537303592) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 11006148640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798001593970114710) (lf 3473723)) (node (node (lf 6715326495144419672198) (lf 138553498501216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548467) (lf 7315726437) (lf 3416479)) (node (node (lf 29140078370853) (lf 90170355646496) (lf 29140078370853) (lf 29140078370853)) (lf 46734412128261) (lf 1135037413930401964) (lf 116559910174766))) (node (node (node (lf 11208417415) (lf 9297933718055750565916) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 2097403) (lf 61026049777679) (lf 61026049777679)) (lf 6510223437) (lf 3326211)) (node (node (lf 29139004465157) (lf 9298077839840896450600) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 15972810784) (lf 135802102669463) (lf 135802102669463)) (lf 1728667) (lf 3293511)) (node (node (lf 10330428900450345598996) (lf 1130494775330652172) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4362575901) (lf 16443547845) (lf 95667712540696)) (node (node (lf 10847144912193109417990) (lf 891802896575283236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1035945575462789254) (lf 16577880243) (lf 1490998))) (node (node (node (lf 900812294652502150) (lf 9298113862040845713436) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11678351528) (lf 738665108095631368) (lf 11678351528) (lf 11678351528)) (lf 14430134419) (lf 3490073)) (node (node (lf 117108525670533) (lf 7822338316140471222316) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 8560118003799113007142) (lf 35737953558553) (lf 35737953558553)) (lf 15101305037) (lf 3391835)) (node (node (lf 1269899) (lf 747682759824424974) (lf 1269899) (lf 1269899)) (lf 16980091053) (lf 16577847527) (lf 112160655638556)) (node (node (lf 57727112241161) (lf 1130531060959739942) (lf 57727112241161) (lf 57727112241161)) (lf 128107132035209) (lf 1103514964915290292) (lf 1753174)))) (node (node (node (node (lf 2483134469) (lf 6715398552731947221016) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 1130538759554515012) (lf 3154485291) (lf 3154485291)) (lf 100344827939109294114947140) (lf 206716105818168)) (node (node (lf 774704907278172292) (lf 100066161770526) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025196665124454420) (lf 108861181181966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1540295949585891398) (lf 3359023)) (node (node (lf 100615985504407) (lf 9298167918430513791028) (lf 100615985504407) (lf 100615985504407)) (lf 106115288604825) (lf 123709958095056) (lf 3285391)) (node (node (lf 8191210140077751713934) (lf 16845537300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11806208975238779568160) (lf 68726792478765) (lf 95669054717996))) (node (node (node (lf 2617319431) (lf 6420178592157042720796) (lf 2617319431) (lf 2617319431)) (node (lf 11611234445) (lf 1130534362313244752) (lf 11611234445) (lf 11611234445)) (lf 8707854107422429315212) (lf 25636552766)) (node (node (lf 1543675923) (lf 7379508369780556333096) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 1044926379994693664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1558296054108602394) (lf 3408193)) (node (node (lf 7896026205551489900678) (lf 1130494775062216712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1564843) (lf 7315693637) (lf 3539325)) (node (node (lf 10773348927599102173188) (lf 138001997414432) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 11953940565910847266820) (lf 909359) (lf 138550143057966))) (node (node (node (lf 1122313) (lf 95667980976156) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 1130537662458789992) (lf 11745452175) (lf 11745452175)) (lf 123159329734856) (lf 3514795)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 140753863868448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810525) (lf 3457359)) (node (node (lf 101715094446217) (lf 1130517865075179532) (lf 101715094446217) (lf 101715094446217)) (lf 8389107765) (lf 7449944167) (lf 112160387203096)) (node (node (lf 127005875364007) (lf 1044925283906158628) (lf 127005875364007) (lf 127005875364007)) (lf 40136939708425) (lf 8389566549) (lf 116561118134336))) (node (node (node (lf 11476770955) (lf 92369580261406) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9127067656) (lf 1466419) (lf 1466419)) (lf 12544308438262509879364) (lf 3490077)) (node (node (lf 7822122132367603810436) (lf 7084360467899201519662) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 135252279214136) (lf 35737953542169) (lf 35737953542169)) (lf 16980353237) (lf 3375457)) (node (node (lf 85837127663780156267462668) (lf 1130512367651176462) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4362592303) (lf 16577781927) (lf 138548935098396)) (node (node (lf 57728185999369) (lf 1130512370469748792) (lf 57728185999369) (lf 57728185999369)) (lf 1044945627757707400) (lf 7986896983) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 1204357) (lf 7526974227183351070744) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1130533261190987832) (lf 15637749927) (lf 15637749927)) (lf 13758980235) (lf 7986667575)) (node (node (lf 1155085) (lf 8264916051025648255006) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8560027915313891016712) (lf 12282388627) (lf 12282388627)) (lf 134704470319301) (lf 3473695)) (node (node (lf 17044108140551) (lf 7527136368864564609070) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362543129) (lf 1153051260938453072) (lf 4362543129) (lf 4362543129)) (lf 15101321431) (lf 3539297)) (node (node (lf 990895282651873420) (lf 1044920335231418382) (lf 990895282651873420) (lf 990895282651873420)) (lf 516151) (lf 128108541542600) (lf 105563719991326))) (node (node (node (lf 9463472261) (lf 7527136356769936703512) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981860438154) (lf 1130533262130511942) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 130305886871749) (lf 2072701)) (node (node (lf 2080497675) (lf 105563719991326) (lf 2080497675) (lf 2080497675)) (node (lf 103916265447573) (lf 9076626829067826954262) (lf 103916265447573) (lf 103916265447573)) (lf 122609976533143) (lf 3522869)) (node (node (lf 100615985488019) (lf 116561118134336) (lf 100615985488019) (lf 100615985488019)) (lf 499763) (lf 1892581) (lf 3424633)) (node (node (lf 53328528793625) (lf 891797948437413910) (lf 53328528793625) (lf 53328528793625)) (lf 1441187618913452064) (lf 139104127639725) (lf 116559775957036))) (node (node (node (lf 9597689991) (lf 86871887822876) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 15838961772) (lf 15906218149) (lf 15906218149)) (lf 7449747471) (lf 17249042624)) (node (node (lf 7748434236364146507923) (lf 7527172394363048755240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 13288128544) (lf 65424633159703) (lf 65424633159703)) (lf 1810587) (lf 3547567)) (node (node (lf 31337759301653) (lf 10402988040) (lf 31337759301653) (lf 31337759301653)) (lf 2056371) (lf 15906709733) (lf 3473791)) (node (node (lf 1026919682631073957) (lf 130852286480416) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1026932878649892996) (lf 16040902830) (lf 123157382692916))) (node (node (node (lf 92919001325703) (lf 7527136358968959959068) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040452239) (lf 1130537662861443182) (lf 16040452239) (lf 16040452239)) (lf 5839167571) (lf 3293449)) (node (node (lf 86321931657349) (lf 9297969755648862617644) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 8560118002699601379364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820749) (lf 3424597)) (node (node (lf 101165338640520) (lf 1130534357749841932) (lf 101165338640520) (lf 101165338640520)) (lf 12953559213) (lf 7449927719) (lf 86871887822876)) (node (node (lf 1035927981128999046) (lf 891803996086911014) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 114912455614661) (lf 139104664576181) (lf 116561923440716)))) (node (node (node (node (lf 80273610948740) (lf 7084261376612771282968) (lf 80273610948740) (lf 80273610948740)) (node (lf 15637749925) (lf 1130517868833275972) (lf 15637749925) (lf 15637749925)) (lf 59928820162635) (lf 135805928128694)) (node (node (lf 42334217805837) (lf 7084333437505344225310) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987412501) (lf 101164197019656) (lf 64324987412501) (lf 64324987412501)) (lf 990909030104334484) (lf 3309861)) (node (node (lf 30238650327059) (lf 109962840309806) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 135255903092846) (lf 101717107974297) (lf 101717107974297)) (lf 1843297) (lf 3309923)) (node (node (lf 10551816850933027127318) (lf 1130534357884059662) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12953575607) (lf 128108541313192) (lf 1294366))) (node (node (node (lf 10000375941) (lf 9298023787849274884120) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1130538759688732742) (lf 59926403915789) (lf 59926403915789)) (lf 130306155323533) (lf 1711436585126035516)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 1153056754604359702) (lf 103915996881045) (lf 103915996881045)) (lf 1108007568553951382) (lf 3359035)) (node (node (lf 118208171532423) (lf 9298113888429124780108) (lf 118208171532423) (lf 118208171532423)) (lf 417835) (lf 1990887) (lf 3219847)) (node (node (lf 53330676293661) (lf 1130531059885998102) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620231151800) (lf 1135037413930598604) (lf 100067235512366))) (node (node (node (lf 10134610055) (lf 7822194192156302082076) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 16375832692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1504262754050588686) (lf 3187075)) (node (node (lf 46731190542357) (lf 7822338313941447966760) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 140751447654432) (lf 101717107957927) (lf 101717107957927)) (lf 1826971) (lf 3293509)) (node (node (lf 31338296188949) (lf 1130537656016338952) (lf 31338296188949) (lf 31338296188949)) (lf 9224227824150015983770) (lf 16443613413) (lf 86871619387416)) (node (node (lf 30239724216359) (lf 1130494776941264932) (lf 30239724216359) (lf 30239724216359)) (lf 12027736550504451858438) (lf 16443662547) (lf 112162400469046))) (node (node (node (lf 756688309476966532) (lf 9298023790048298139676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953444525) (lf 1130538762775740532) (lf 12953444525) (lf 12953444525)) (lf 16309199059) (lf 3277077)) (node (node (lf 117108257235077) (lf 7822284272944942678060) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 9003074047650059616292) (lf 31339772813337) (lf 31339772813337)) (lf 6241755165) (lf 3424599)) (node (node (lf 1286299) (lf 698140415144149006) (lf 1286299) (lf 1286299)) (lf 12685058205) (lf 16577798375) (lf 98966515908636)) (node (node (lf 57727112241189) (lf 11141341222) (lf 57727112241189) (lf 57727112241189)) (lf 128107132035269) (lf 1135041812513980628) (lf 123159530176596)))) (node (node (node (node (lf 2483101701) (lf 7084324427007554584600) (lf 2483101701) (lf 2483101701)) (node (lf 12416524425) (lf 1130533261996294212) (lf 12416524425) (lf 12416524425)) (lf 44535388872717) (lf 7986815033)) (node (node (lf 95118293049477) (lf 9297942726354516951070) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 675618011578810382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1098999269653250196) (lf 3391789)) (node (node (lf 100615582834835) (lf 9298023803242437673012) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703145) (lf 17181884534) (lf 106115288703145) (lf 106115288703145)) (lf 1585320401323032608) (lf 3342697)) (node (node (lf 999886538786652302) (lf 1130512368053829652) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819292319) (lf 15906726059) (lf 116559507521576))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 1130531063778312272) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8117504253868195217548) (lf 9335178535360133824700)) (node (node (lf 95668115988618) (lf 7822194198753371848744) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759956) (lf 1044925280483049504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761939) (lf 3522875)) (node (node (lf 7895918115861830975622) (lf 1130480481410842632) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548459) (lf 7047258181) (lf 3441021)) (node (node (lf 29140078338053) (lf 91269867290656) (lf 29140078338053) (lf 29140078338053)) (lf 55530505150469) (lf 1135037413527748780) (lf 117659421818926))) (node (node (node (lf 13355901063) (lf 6715398554930970476572) (lf 13355901063) (lf 13355901063)) (node (lf 11142112669538808283150) (lf 1130533264412213352) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 6510223433) (lf 3416479)) (node (node (lf 46732801187861) (lf 8265096200508301541416) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 16375513120) (lf 100617327796375) (lf 100617327796375)) (lf 2056395) (lf 3391821)) (node (node (lf 10330428900450345582600) (lf 1130504670935449612) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8389140541) (lf 16443547813) (lf 98966247473176)) (node (node (lf 100617059377319) (lf 1130512369127571492) (lf 100617059377319) (lf 100617059377319)) (lf 126458200121478) (lf 2007157) (lf 138550679928886))) (node (node (node (lf 900812294652502148) (lf 138548935098396) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12886327468) (lf 747672307484590088) (lf 12886327468) (lf 12886327468)) (lf 1089988771796639890) (lf 3375389)) (node (node (lf 117110136348821) (lf 116559775957036) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543159) (lf 1153055656166457382) (lf 4362543159) (lf 4362543159)) (lf 16980386013) (lf 3440987)) (node (node (lf 1286173) (lf 1130494775464869902) (lf 1286173) (lf 1286173)) (lf 16980091037) (lf 16040911047) (lf 116558702215196)) (node (node (lf 31338833158153) (lf 1071947981182058534) (lf 31338833158153) (lf 31338833158153)) (lf 1044949476249747652) (lf 1135041811574325428) (lf 1835104)))) (node (node (node (node (lf 4630618117) (lf 7084333434206809341976) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 13288824902) (lf 11745468587) (lf 11745468587)) (lf 100344237589254090412032012) (lf 206715971502136)) (node (node (lf 918828891447050372) (lf 9297978755151535980574) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593222676) (lf 130851414065166) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1540295949585891350) (lf 3457327)) (node (node (lf 118208171548823) (lf 7527136373262611120182) (lf 118208171548823) (lf 118208171548823)) (lf 864792845495992488) (lf 140752589668572) (lf 3482023)) (node (node (lf 18144022470681) (lf 1130533258775068692) (lf 18144022470681) (lf 18144022470681)) (lf 1441187619047702584) (lf 68726792233005) (lf 98967589650476))) (node (node (node (lf 4764803079) (lf 7084261378811794538524) (lf 4764803079) (lf 4764803079)) (node (lf 15906218155) (lf 1130537660848177232) (lf 15906218155) (lf 15906218155)) (lf 8707854109071898083468) (lf 25636487230)) (node (node (lf 10134659219) (lf 7527082322370501181480) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 936849882931986464) (lf 1499191) (lf 1499191)) (lf 1827037) (lf 3440961)) (node (node (lf 7896026205551422750854) (lf 1130504670667014152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1564827) (lf 7315693605) (lf 3359103)) (node (node (lf 99517413531813) (lf 1269792) (lf 99517413531813) (lf 99517413531813)) (lf 117111747322053) (lf 16040935654) (lf 100067638165556))) (node (node (node (lf 9740061028098481635332) (lf 7084369465202851627036) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452267) (lf 1130538761970434152) (lf 16040452267) (lf 16040452267)) (lf 14027423944) (lf 3547567)) (node (node (lf 117108257235091) (lf 6715398563727063498796) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 6789149506826970382372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321749) (lf 3277139)) (node (node (lf 828746454143238280) (lf 10403020812) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094009373) (lf 7047274567) (lf 116558433779736)) (node (node (lf 127005338427527) (lf 1071946881670430756) (lf 127005338427527) (lf 127005338427527)) (lf 57729259986953) (lf 8389566517) (lf 123158187999296))) (node (node (node (lf 13624254603) (lf 6420241643651337650206) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1044909887320227848) (lf 3691421747) (lf 3691421747)) (lf 12544200348022960848916) (lf 3522845)) (node (node (lf 7822230218758660702340) (lf 7084369475098456277038) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543157) (lf 9003074058645175894072) (lf 4362543157) (lf 4362543157)) (lf 14832803997) (lf 3408225)) (node (node (lf 103914386137229) (lf 936833944174329870) (lf 103914386137229) (lf 103914386137229)) (lf 4362592287) (lf 15503777959) (lf 92369580261406)) (node (node (lf 11342766245) (lf 1130517868027969592) (lf 11342766245) (lf 11342766245)) (lf 1044949476249747592) (lf 974951) (lf 6346382606463792283672))))))
set_option maxRecDepth 524288 in
private def p19673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c03742db85b62ea20f1c2d30afa078a167c1e703ca0b3c13045b78a0616da372c7350dc92d665ac839c8def30b430542a78ac20a9a11fc597047d1bbe25e86ef0e521bda61ec2d1172930ee03f84da986f15f461b47178afa182a357c59509b5129633487170b09128625284a08953015c25483d4892f1d0435783308927124c2608496987313fc0c14bf18ade1622153c2c103a50a8615382a1069d1b562c985a28d2b1a5436a44a18942136a11fc25d047e0204113472f824a059a385c5d1069d1996397870b0a49018633280608ad300f42b48bf0986f0b4c0f344b3896616ba365c4a709b5199633286ca986b17343054c33840e1622618c56b03a5092624c860e847b092411e834e8d2b1bec34a4c2f899610d2616c5310b8130ae2d884b38a6217ba258c4b1099212ca614c0591755309e23684ae8ccf0194172c6fb0ccd0b8e171833b05c930962f782850be5308e00380030269308600181368ce31c7433842bd80a60f4a15cc2bd066a0ae260fc4f3183b141c28e4b9580b22e5260dc11f0a1612ba473c0eb09fe1242472c8e7122e0d8447248e786ae0d441a988e69547009c0378009013d04f60a88aa2827304f400581389833306460d8ab703ee2b0a60dc1fb03fa2aca60cca7f14f207e453a4c17806207125a4c37f178d17de279851c8be717dc29585f28b6f003404a8b488b6b16dc29485b48d371c7c34d4c158bbe17844944c13843a0962608c07b0139303e2e685550be130361ca82dc981702fc09b47178d721c5a00ec01d045e06ea604c0bf01fd301e03d80b4980b01ec0584bfd80f6027a308c6210c91183e307852f0c21148e0718bfc844302d4110807b049d148629184bf0a41300e3a586b786621b1c35b4c01859a2ffe3a286ab8e521aaa5fec4ff07492fee306860b05b612b216ac2d50959061e0b7818697f301ec0594bf78442003a5fac74f0e9a068c3b04bf38ada16fa5f8c2c303a5170e13285790b852bf6589861915f92fbe02283ce97db0a041a74af98c2a2be207ec03701f91f2e5f687cb0bba1f125f6c5df0bc21fca346c68d0ccb1cbc332473f8b8a1c42371c73f0e821b8a5f5c5dd13451b9e39486e697d31f843bd81a10f1d2f9e29986230ba6136a5f2c56d0b111cce1be839e8caf1ccc32b8be38dfe1452393c7370c3a196632c872697c3138c31446d38e5a1b4a5efc74f03421d6a315c35d0c55161e2b685868a73188c29c4bdd8a6e0f841dd45cf847e0d3a29cc5cf09b500861488539004206f25edc5ed0c652f6605f80fc97af06641cc80b897ab100c270841e8147047c285819c8143028400280a2967f0e5c59f4bc7978e14525e9c16d070a04240c74bd182da0e240558190979f17a42f28532979b180431c4bcb86c2167c3174bc98a2e2f1e1d18bc58e061c14361419982e206625e1c4df0a212f0624f8b890d0918d628086348423188431986350b9a153c29940778056155c1558211039501d603b800300e92efe03f8425013d2ede02b8bb6977b145c5ddc63f17732c9437e46738e5219ca5dbc4a90af60f5a5dac2e1095e0a04236810097670a241a74bb185020b7a5d7c039001d263e23684da931b263c4c684da975b156401c83c68d9f1bec3674ba38e5e1a3259dc0c1069d02160ba808484c3098412d834e8d032e8c34046878cb61a1a36ecb3b0db92eae2bf83d2975315f40f34ba788b6147232ec4f90cb92e961b9818497471d0437e4ba181ea038c0074b9f81be03bc0074b9d8a6217c20c2c4ff03092e6e27d848e970f15fc1eb4b8582de2e1a390c46d092919ae390866a8e3305bc5c2466f8e3a19ba353c7210e31197e32f86a69733188431a4b978e5e1b2a5cac57f03cd2e4e38c87210d992e4637e86eb8e821baa5c7c6790dfd196e32d86dc8d2f1cd434b4b8d965e1bfa5c5c6eb0e821cc2378c7050de12e2632c86ee96fb05bc5be4b878a062e161b481868cfb140c33e4b838d4a1ca433d4b7d8a0a2df25c0c6cb0e5e1c4a5bfc17102ea02ca5bec377030d2dee2ef835d0c592de6592863c96ef1cfc3a086a08b23149c306458f8b1e149c2c84b758a5e14c42df4b738a4e14a42df4b71874e1cea5b7c63d16db2c943984b6b8e862da65978b5d86b62d725b3c39f064e0b325b2c2e7068609aa5b1c099030d2d861d08b230c7d2d7e31083750b5a18da330c6610d520b325aec4f10bbe18b25adcb4d07412d6635e86798e6a19e25abcb4d073d066e057819a8d471cd43514b5588ce12025a9c467093d2d46140821f06da0d3a5a7c16b09e205e25a6cb2f0d792d2e1b780e907492d260c3818306de03fa5a3c27f05992d1618a8166968713c43164b4181e205a259fc171023a0662348c5490b0d171e2aa83c88b8b1cb434840b98b8a14b42e340b7816e002405c4b3d88b61f92384c74b073e1b1632f86c48c9f193c384852496771c7c3a34b398242059a59bc63f04b21d1c34fc71f0d3d1a763a0869c966b02fc0074b3382e2066a598c46d09212cbe39a8732965b05b41bf83a303222cae35d8b298e821a02593c7490d131c143444b258e821cfa25cc73f0e8e198432d87310dba18bc25c844e96471cfc3a086ba8cfb05bc04d865d86e6061a1d3c65d0cf906160b780eb03090e960b78184864b0e9c19283a4964305ac2728355035e05e258fc16d06fe063a58ec06d02d1) (ReplayFast.packedGroup 6 0xbfc66046ed8dda2cbc6544d2589f22d2a691c0e91a3d34862f084e70dc5347e1bb83a48c6b0ddc5be842f0c69096605585bd04b134761cf8b230c79346e28386470a3d34662788c8e9803325c3018c008d431aa43504d0389ee340a68bc4e316f534561c882749a270dac3218c809a230dac5cc4331871a181c1984d0f86ca0c641d74d0d80a20782676cced0e6d342e1c6863e9a130d640da8301053d341e07481809a0b154c0e44cbf819232fa63bc54f18ee16ca681c643173134061b283ae955706345554cff8c0233f63938b428d631874650863c866304443208b2703250b260e7838502da0cc435886ab0d3e0b22649c4f3192533ee0e38cf98aae154c31b4235843a08d267bc377173133d62768bca99e70ddc0c246998d4a1a62678c39f0d7633be5928ccc8cbf197c3954ced8dce1202675c1db181933a63008ce7870218f2672c6f1093d338e301861c8dc7119c30084810dc618f2670cb2519bf0e3466641bf837e0aca66ec281056d336e265843a881b1b7c373840d08f90f262a883c896af0d5c5ab862c991b13a430e8c8d0c59336630382cd17fe18f220ec4030839335e27c865d074a00bc04980db001d335613f8ccb86ba332a669c6ab0d093346283845f0a39333e23880c6999b180431e42c98592063412b4ccb85361a9439b862c99930c740338166998f2df4282824b173133160df82b4998711b42564cc18bc2187265fc5d7056d0b2e0e782ca997b09fc30181cf05961aac3a28c96997703c415b4c8b8a56322a65cc73b0dd2144265bc6031946325a5f0cc970bba1d0c5978be0996b0bec3018c970bba328a343c4e916f5113e343844e9967142459f463b8c0e09fc31d4cb188061b7229cc5390be932be2de863e96df18045b74cad819a05e236ec63f0dba113a655c4e90bba18b2210c403084132a62ee8b42994f03dc1d24ca596da18b2651c61d194319643a24c9f96da325a487c5bd121d327627c8bd49937181c31e4c99964a325e1c38c958c0618f2649c5070a3d32461ac84e7011e035c0be4c8f870e180c5b78b7a991b196439b46f18de21d2235cc6b90e75322e29885ae991300d40e24c87820617e41704c8589f21c62641c4f9030d32061c78313075d31fe0ac8c0a98fb1d54055874e98f7153401581c88e1b0fb43864b35809e2cd263cc0c10515150623d854084d301441344c778a6217d263ac03103910ea61d4834e98c715646314213806a084a639c50b166531c62e8828a98df00d42ab82b1039520de22a8836894f129c1eb4c6d8ab200e41e54c6b844e0d3a634c01900c9319e29885290be908061008c3c98cb082c15581ca98c700e41e44c61894a018a622c255087d171e01b85c68db300cc62244bd88421b6425e4213842615342a1c2a9039506f6149854303791666202859898bf0a041704c5d8afe079262dc55703953166140839505c1315e29381c898ab03c45984c538232031a365c54d0391128e25186ca980715640e5463b980618ea628c18d0f11313e2ac81c8989b09140e44c39805a0fcc039457981d20dbc28183a4887f15840fa81d0887310e4261843e84d309a42bc481390261cd22cbc39705c1090612085971871312e14082b2989308942994c4789160f2a61cc07d044d2f765b98be495d315b46194a9b95362bac2228ae895db10545ee4ae995d62ba40268aec9867151c2c44bfb875a09ea153c39b04f5010e02182a695db111c1eb857715d92f6e013806e8e6b007c39a45418a820ef22c6c56f0b192f561b483a496eb0e4c0ca4b658506031a5b1c7d502221fd2102c20500961c725a4c509032d171e24585c68e1b01343864af9880e02124ebc9d513ae136a416c39516c9204e5c0874090131d0429b80230e262e5c1de47418a6e161234ac6950a7d1cd620b8bdc8e5b2dd461647298a122cca38fc4f903051c7613285798af20792337c66f00011c3e4168813034220221eac57f07a91c362b883d48e0b139428a42cf8afa2fea101c203059d1c0e0d48b488def15d437b4217808e085a37dc54718651be63098af8827b054c09e46f58c422f6a379c45517a905e60b58178832305b40c846c78a062d8a0bdc16b02f505f60b5817c832705b40c9418f82da063a0cdc39903351ab636386ac8cff1b1c33f46e98e0a1c0a36dc7050dd11ae638286da8ceb1c1433a46558d721952334c6b90cd1194e37d86528db31c7c36c46a58e521a9235ac7350d69194639a86508daf1cd436b46df8e821b7a354c7410d511ace38e86b28c9b1cb432645258e1e1492370c70d0a4912f637c84bc8dbf1bcc25e46b58dea12f2235c6e108d51ace36f846a86631acc19846b18d6a0cc2328c6b10661000632880008c9b193400046538ca6000232ac655000130ae318854f185530c60b78c388a7f0114618401d8a7e0072051c171014518d63108634804307e4010465d82de1972063c173018d2c7e0d48b1e830305bc0c0418382de060a0c4c16f0311166631285988c671884319419782e2065a0cec171033906560b881948c6f188431b4b4386c62d0a16dc05505b512a62bd84a896bf14045af4c45885a0f1a621c343067a0b7a620c115001d30fe025820504c6079210bc21700dd2d461ca8b508413012c1048c36854f07cc1534c2d8aea182a124c2bf04912ea60248ba88e7f1cfc2c24ba98276)) (q (ReplayFast.packedGroup 6 0x313a39fc36b1a051c362828d2c8df7085463d466f871a2ca4592866e8d1f0e4c69b466f89b2063c2fc8103095d13be2778d508ccf142428f458d830e352404f458b874a061c03d8ba08a7f03d40c444d9871a18f226ac36309e219e45978179197e2d0a267c4e9019e0d8c0bc44b383ae303224dcb29164a063c162863c887f0dcc66b4431860e0c92213c96112be136a1f6cbc1031d0f561b78184879301e400d866e878f042c0c743498a2a0d165dc863c867f04741cb82dc86470d5c65542e789e205ea16dc4270862136a168c0c118e10b1e01e843e840b00dc62341e18a9e12ca0e8c19f034e1de20ddc73f03a1009601285450375053e333868e828b06bc0d487fc8287068c40241358e92325a05dc537077500b601881428023291c016801081630eb4323402d805a02c405d89ef03da276205dc0bb0b7202c40f482471afa000c1a4833f16fe35e205dc1e915d2292a058c5470ae6355a030c0391af900b601689468023291c0168011128e290c0fa89ee8023291c09a855303d2091c05881c71afa00e401a8011005a053c05d89471352260c01d8a431422266c5278d67028a01846ac4135805a251c09a8a42829f05cc26784d502e2015416d82d1187a12ac09f413583f62762058c02d128e290c0fe8a00805b07a405887e5005a04d40258d6117560f1a09bc12502c504d62b9858a805b02c417381e912fe00b409b858f03c102c617381e912fe02c44f781eb13b102c61738135099e131c05883eb1aee1474014806b12f6053c4cd40b183d225fc1738205009602c41638322816305d40b8826301610c8e19181f9130e288c2258a588647136426784c709aa275c4b9844b13bd0b9e0168a008287154c12681c8826b04d40a182c7136d050e01689b903d207ac0a141e193ba07ac4f94137826e07e40f989cc826f27440f789e0826b00b40f489b9138607e40a1402d83d2133c26a813502b604dc0168c371ac212bc16381e107aa0f1c3f242c78ae61bea016c13502b607a426784d5005a0b1c2a383ed1ab61c32163c1371abe1eda016c13716fe04dc09a81e9005a163c0f0c06b117500b609a81e9005a01ac6c0402d826a056c26784d5095a04dc0b981750fca0f1c0168baf146a2a6a09bc13500d204dc3f2414392fe26d209bc1e9026a056c03480470096013409b800302ba131c26a8d69078e27541e48077092104de26784d5095a0cfc1a2854715d216341738137028625d44f3844b13ed050e50f84cf09b2131c26a8171028629a44e3898d058e126c0c6889a8287112c4c1413792de04dc4d3413583d225fc4ec8135028607a4023804b009a01244b789a5134e07bc4d68ae9026f112c4d84135828607a41918137026a07841688a3483c307a426784d5135a07bc6b289a4826b07a40b984cf09aa05c409a89ad03de269461b8b95096904de0f4817302e204dc4d681ef134a08144d88b87134e26cc0f082630a7d26ce10289b1134e26cc61f853e9367269c4d8817502e20774058853f889625ba191c173067e0d140b8854717e214fc09b8589064615cc173432386460eb44d9497f805635f229fc58f099e13541f684aa828714fc4df802902de133c263817113d6147c0a183ad12fd27ae014814312f525fe5ef874c8287050c4cd497b82e205bc5fa47b79afe27ba29fc1e900de07a426782171b0601340258c7d02060d2419f84d502e22754574826b095a27bc29f897f0f6e28ea29fc349067e012c135804d12f6111429f497b82e225ec51487b784aa1eda4eacd8513d6361c22289d513cd361e4c381ef12e9361626784d9098e135457589d7088a25ca51aca4303de27ba4f5c9eb03de28d263ec1e91af91ede63e878302161eda6c1c1e900ea01bc1fa804b1b0327bc6be8d7f93b207bc52149d5944607bc4ea4d7d848e34126bdc2190b1d35e613582749aef05cc0ba8059001d35d613380b68177098c05d4d5f82e605d46af4c6598ca072c6b9c2a9092135c60d188a09adf14d40fa8584817705d40b88051017535b627287029ad713c41b1862e96572cac1d04d69805a01341e34d6787c6284262ec05918b91b0634d86c09a9b13c46a64d65986e12ba29fc4d9099e131c26a897f131a110c4bd43cf992e2c9c5e942498b8a1b4c29f8249079d19be33780d88b17151c2c543c79422290c1ed8a1e805b154401683f1078d358e1fa858e9ac305cc0ba802d001d357e015800e9abb15cc2c44d5b8b1a12ba479c8f3109a068c4414b9d973a16c26acc5411335355e0f4858887af12bc1eb4d5585a618321e3c42b078d22ee0b98175001d1a3616188ba80bf1a3402f4d5386fe0e8237ac4fd06e21bd20e3c2ab038d3546047817a9a9f15442a7848c9a9b2d6c3174d4b89ca32b26a4cb7d005e347a6a3c1af03621d326a2c129025e003a6a1c46d091d108627084209a83179c2f585329a7f325c5dc85149a7b0e5c2858131033114be29785270be934ee1cb811d032934e6285811f032d34de285811f033134d61cb812d032934ce04c81889a63064411cc6810a2908ce11c8329046534be3b981a30f0d07660ec82e29a5b0ddc3194cf78a0a33da68fc5051a3d309661282b2846b0d4c11a4b7784fe32545bb829c9a57155c0e64d238a0a348a694c0eb1861341e1b78d069797138465c8bca9a4f075c1714cc18246059a650c63d1942) (q (ReplayFast.packedGroup 6 0xc5c6804cd38246011c0b3419384fe0bb41c5860702220b2c6698192997b0bb41c58cbc8d530dcc354453f89fe0dcc04b853e9233177448c4d159a2a0eba6dec351053536ee35d8d32830702640c14db99a92279a6dbc35107452f9e2bd8be69b6b180458b4add8be62b724f5c4cb13d536ce0698b54859b09fc17782cc8d130e343448ccc8a1b143426d4a699a3e352407f44b3872a075c1c684b314d20b7a188c38f06220eba49ac935126324c447d4db186ea0d3a5b4c35b16d136a627d843d1b5210ea6d7c5530b5d2e0e1ad8b831b2536b6302861c9b57003400580b49b530efc23149338bc224ca6d3c28905bd0a6613f829896c30e045b04da588c62b3a6d1cd370c1d36862f184e901a6332a6cfc35119b136761aa83a296f32de435d4d9b9b262dc43434b8381ae2e0a5a7c10d17390b8614382e0851f1cc433b835b169e0a3c5a1496f89e225ba66cc38119b1059603681649b3308b424b4d978b363442611c5710a6519ee1cb8c2282ab055433d4b6996d21af466cc2ff07410a561b1829488df0a1c259428b88e211bc1454b9d870e3362544c54f17390cfe69d811d15120cfa6cac54d0395310e12d8c4292df25bc5ae42958cf22cbc5a782951685364e1ad84eb01ae05e26c8c5f9095d260e1c289829b1f19e40bc4c038072300a6c6c5490be12e0e5c1829a92df1cec1d3896e80df001c005806e9b1700c462d4d89806200bc1594d8786e2352c1d74d858c022c9431c4caf995e1aea5f8cd7f17e2027a4f0c37113c218da6c1cbd91ab5360615b8035056935fe0048003013d126e1c3849b0ced35e61c6818e9aef0dc42f684fd0c6d35be1c681909ad30f0c07c8b9a9acb0e646b244d189f610f4268849496f30e045bc4d679a76098c19f4c7586de31d26b2cbdb015e01240ca4d619ab600ac1594c7581d231d468349318b3e24c224fc4b7093d2be6111809515f10e761bd839c9abf11b4395c3bf173516c62a785b08d5b1ab4395499b86de266c07b8c749ab70acc66381c89ab3154c2d846418c0e19026abc46d09f60efc246412d825a049c00742858c460a124c7c4fb131d354600180b49a970ab43864235846a34ca514c5d90c9d1646281836f145107062e685910bdd03ce1b780f3038134ce1a983a288631aec21846858d0a0556339815493a3226c1b7816f0a0615e436385b713a225ea696c607128e119c0868ce49a070c240ab4cdb96da30da63accc718ea0aca66bcb2f1955293e1c68b29164a293a663c2b30aae0ada662c6d70dca107c25d847c931b0a044c649e1856a154c4f04cbf86c232aa344c7490d120f1a657cb2509b132b633c86bd07020e8a653cb2519370e2c6574c99808e01ba64ac50b033932361c98b329847142c098819c951b15ec306466d8c0a119c088849e81b319b406c4a8998460b82540ca89150207e45464ac389a613142474a7f94fe29e455c81f515850ab61568d1e87db18141f64c8786da347c156824a9733192c5cc4c7d89d631f2125c50516fa092c31b4c7f89d60d5463ec0cf02f131ee0908cea98e30e4c1d74a698bf2040c5344c4f8996024c0424c4d86c62d3a1f6c46707d929661c68a591a15312614082dc988f06640278b32988b0db4079809703012f6e0378bdb00520602620c731187f2c944a34c3d8c922b6a4a8ca0b14c207f44a84c238afa01440f24abd8ade1832558cc23009201ba53bc38d128e044452c4a7594ea07dc0f88ab094eb29dc0f58a7494ff2af40f981f114fd2af655e81fd14ed30de1c58ccc980b19141d742a385460d3a5fac04902752fc6003813a826b1a2409a42cd82120b324cdc4ff13352f7e1d186bb164a32ba5e0c3570c59184630889ca975f1aec1924bab89d605e25c9c2f7064a1aec592838119291b0607882b8846b1b0411a41c183820aca5c3c5ed13492dfe1c083a119321aea57ec033091d2bee023804f02c12a6e09183d1096129a626c8a59964e063a527c4d9190e063a525c3050649291e25f8cda948713745a54a3b8d760e8a08dc11b188126e61ab89b90745276602380728d53026c4ec469d822a333a179c6a90d3a073c179825693cf02bc4f34a358bba3232514c0f31a6506ce0d982b294472844683425785960cbc12b4a1f980a000c5fe4a11966601ec4d84a018bde0ada2d1cb930b4527de07080f3001d27ce1bf830716560f1a4f7c2b90f6e124a404c47b101127ae20389b093cf02b400749e1856a0adc4efc035039119d633a86c293bb0a0c00749d98a0606224ebc3bf01e22e6a4eac0f113492746070800e936b0e944da8186939b31241a749c380621b2a4dcc6bd165e0c8a4dac02f013d26ce0c383a5005e2ff2142c285069d26c60cc8b33009e02d24d6c033079526a6006813a8ba7174c29949a788c22b3a4d2c3bf0925266e07b81888b1713fc2c5498d872e0d3a4c3c0311899226e1b7889a930704440c7497f849e087c13c45978502165a4bdc36f0749204e2b08d6e87c30f8440945b7800a16da210c455084125d60d68d4a92e70dd4663496f86b632b24b0c36d1989257e01e8c4489df0d7c2774947870e326a173c36305cd071e2ab81c68a83008c2a044a78aee129a45dc04918fd226e27f8ca6900b0e4c39447fd95fa184c30b8afa8d8f05bc363419b82e2066a168c36903090a9615282d0840b155410247b78072) (ReplayFast.packedGroup 6 0x15a60f885688ef3106c21343f592920fd470f45af8416188c3108c6f158617ba21bc6250c4216ba1ecce2107b110d610584d7098a10dc016843487b31de41ec8e15114a28923bcce1507b225241ef8a208ec3351c3b087df03561de21ecce15041600ac1ec8d95180626bc7068a24935f385410583d9180600ac6ca81cb0aa607141a08e1d008e1334024819d09ae1314122843d1c460f6c52b8989135e258c20d8c511389388e7068a149ae738645d643d99c3a0d04024804b04160d1c71183d905d20b744f889ab058207cc3c943d99c2a0f6426284d31c1a280c63180771ae5388e5228e2187b2387e105858e9c3b00ac1ec820b00e5386610584d7098a0184559843a9c2b384470a8a131c32184c7048e1b923a294270cc4cd098a189426b834d0ab2385e5f38a528c2f185c30989fb123a286a70ace1107c60f644a4820b1505384e30c89fe9c232914611c54d184516fe31285770b7d28262458a02932728144fd8a091012264a1e9c40107a5374e00c8aec8e2f18943118dd2841707fc105420d8c461c5a105c20b04192a363118a8c9c1724744a74e038c4a382a48ec6230c422472634c053016928be3118621145e184c516891d85562472107c6230c16183424c82bf0d290836106820e8d2b1a542b54c238c4a188c611466388160ac6018824517f908361068a030c46188430c8a510aae17bc48e82b11585092631284d7069a13342628a1d17ce2832106ca0318d20834124848b8c322942124c2490916380a124c9f102a20f7c01f8e070ab607a430b899d14a6005403282490cc5380e2ac8d598c4618842f7415182a22672533c44314cd08361068948961b185c5864c69940628842668559098a189426b834d17ce380a55ec41b0775083e1078a44848f189431082471ab1240e1f18c68914b29141ef894890db180448143dd929228841ee8a12908b188c55e470f9a5e1e343ef81a10ef1050e0a1870f108a06940cf886c908b22940d5884494e3282c30b8a709c1f380c5014e0d94420f6c5094e0b8aee1722704c6171405381e31286230ab214ca702c61914c9380e30b8a529c03318c22d8c6c9bef0dac6fb4dff8ff6167c3f5456186d206020ddc2a9182d05562b081ba819f033c0aa8c7c8c2b0e0427186149bfb137c28a4bc986fe2f221cec2f70739362e06781ad189a2e3c3824bef8a120e4c0cc43bd803214f41de4ab98556362a559c2450f6d270e12289c28ad715ac5f74a7995662ae40f68a789b9b373467348f791ee167c4964dfb8fca11643f54df989f612326fbc6430c652cc62798b309a9f13c42888b8d16851abe6a785af0c4a1aba5a7c27f169d18561ab851506921bfc3838b2f0d8a2f0430a83a088fb0a041878cba86571774276846717861bf437f86e5165e11f431686290656104436f4df587422f1428c4df38a1e192a66cc60106a22de466c4df189ca1dea6f7c7731bdb0d446f5c2ff19e116662d2859899db1a1c2f18cec9bd30e2c1a4424b86ea092a5c3c0f1170d16de0b785b6878f06941e3446f862a11ba6f3c36918e11a7606f869c9bcb13cc333497586b625d2253c057094d2dde1c38b768c770e1c31d4ca1870232826f1c38711fd37661aa8dd897772eec28a4de186c218b26efc35f02f5377667a884c9bb734fc4744dd996b205ea433c0dd10cd2dc65b88cf4878f0dfc1e34dd780aa302a6eac0c902bd027600480030139374e2bf8532913323a453b88f0886710cc44c4dd186e218da6e6cdcd0e910d161a285169b970e045e44d718a32356e5e2832498a70034003809e963b141431b4af587022ef2141c007050603946ad41d18a1e07424c6c171131927de4fb83a495cf0d540bd486788ea219a571c4e109be1f9a56fc12518912b366e587808b1b14145be807b0b192b2e2a4854d05692aa627184df12512a463028aa88db71b6c361487189ca138426f887083a307443a781ad0ecd07460e881a30e992a1e1b88d410c6d26b618d80f1163921d63c0876709de1e22433c28318a521065658acd0c322afa3cac4e309c21fb23b4c795035e1da241fc4e309ca137c43a4145828a35c44334145835206bc4204143828a050c0a2880f035a20fa0a2c1b10289050e0d38142913315444d6487991320c1417b887890ab0d541a9835710a92a0e026802b00e508e611c818e95032a1c5488a8303de07ec5404a91950e07f40f98a8095072a0c0fa8ade950f2a1c54881eb03ee2a02548caf503da2a42543cae715c607c45434d479a8e1dcc0d6875a975f2ca45d74051809e01446244d2f9a5e06bc0d487669b9f260c3e6492589c6138449249dd93ba0d3a6e6c6e90a2d2d6e191835716b51a061bf81918a2e1a040c8489990f60be444c4dcb99ea1e42440c2f711010b2e1c182ca9b9337240d381b10f0d37263a781a90eb528061bf8d308b9b0adc2e68cc71401365e1ab8a34935300244d44cf1870233c2263c6a10535127e24f8b7a8023131c6cb8010970717845c14dc782161a141e34dc588da19ba6e1c12103b60b8a499cc171912060248ec5570be1246648c8933123924662ef89189b8313fc0c34dbf8aa607326a8c09701ce06025ffc0051aa1056e0ad81988167001400180b28ba7174c26d4641870e181c3208bff059536e668f80db1b7234ea0c1c50301ce060a237c11708dd34060888b9c862f)))) (q (q (ReplayFast.packedGroup 6 0xf641a5834104a209ac16389e5042600644aa8663017501de5cb806f0a6a0f646ca891d151a287453783bd0bb61992039c06f07b2365452981d513e2204c4a4403b808a01bc29a801f07b228344a1803b00e62e5c389881313d20754517407387b2082c109895b048a2ae460b8a2d055215044cb403b8032157429a83d913fa07f43a087130e2a2e5c17282130176256c20582b112fa00ec4de81531205011600f8a210416011202cc20b099a134c2bf8b9500b2080416983d680df091c524404587d62a0a011c6170491007e1058045086a056c0ae801f0046257401881c9056226042258b731479008e0228435004601bc0ad820f146e01dc51f815d003e28e42af83d9041601cc64482a91c2501ce29b82130d9e106c51f84c50c42134c4cc849508f623d4497859d0bb2149200fc22900de01140ad820f146e14dc1ec8a39003e28f42c9824512ba106c2d18212803f056c022801f048a257200fc15b008a28e4114806f041e28dc29b8023079a0f641058625003e106c10986cd0b8619ac4f681f5128a01cc048898080ef14dc1ec820b0c4a155c0ae89871472257420d82130d9a1a9c0e382290daa28f42e189ed03ea07cc03b41c78aae082c0e481c7005627fc0fe894480ef251403b89fe841f011421a854d086e15340ad806f008a0f6410586250c4628e41078a3d0aca164c299856f0ae629044f682171386257210bc53d04261b24369864f0bfa15aa107c62517e5056e312815b17e601bc1078415082e011421a815d12ca0ac4222898a841f011421a83cd07b20fdc4954209886a05720adc4431499024603c809080df0114507806f02b628542a686250c46072e2b6853280e700ac02383f700e5056e0228a0f0046082c26683410886111450c897904d227940f981f513f62504015821702b635d20e2c5c91431008e011820b041225640168a170396265401a8045086a09140e287788413008c10581cb132a00d40228a0f086a35f450b841911a5072e0228023086a189431081cb1b5e285a0e5c0450046283c21a83d9041618840e588cd118e167c20c88b5048a25620e5c023039628542af83d9008a0f341fd857d0a4e155c2f78a1d0412083c4f242099436285406482090c32264a2f7c023039638222bec1cb004628542be8617143915f60118045141e189431185330aea01ba0e5c0230c4a188c2a681cb143a15bc29941cb84160f64011854d1aba180c300869513c901be2218a188047011421a820b039617bc011854d00de0324022820b0afa2b0c6ac457d819213142698495147e11ec46c4023839601bc01180c9008a10d41ec820b098a134c2be8557092a22f42af872d101228fa396caed17021cb245eca3714ba105423d88ce8afb072c0228435041615f451b85ef882a234a2bec1cb00de008c02283d90416261c29e855f0b0a1c4c5cb8aed042625720e5c045086a189431081cb1b5e28e20e5c5af00de03245618045079a0f6410581cb0b020fdc464847b14a1072e03780c91586011421a83cd07b2082c0e585ef08f623241fb815d0af9072e1058417119e11ec5328a6715d22972037c20b098a134c0e58c6f091a01ba396c55f0e8117be1058a65005a25a2037c20b039631bc0228435079a0f64310806f147e1cb445f895d0bde0fec45e45ef841631bc51f8621118617bc51c48c38a9a10da45fc20b008a00b43bc8a38917b23242ee88cc8ef3011421a83cd07b2082c3108987048a15341fd88cd118e167c45a472d80de072c01a8045086a082c396895d048a07160e28aa301d20282396c06f008a10d40e5815d1472082c6378a3f0c4217be20d88d50bba233a109c01f1579057631286211b5d01be0e58213082a105c0ae806e8afb1534105898712c9057601a820b0a9a261c1058d7d12c901be20b8415041631bc037815d041631bc0168a071c0a295a0aec95712d218644b1406f841631bc02283cd07b218842a182a90aa62994037815c8427011421a820b0426233a037c06f07f5084e0e5820b008a10d431088d509d20f6446383cd0c4a188c2668341068e134c1fb854d042614cc2b9856f05be12ac46185dd11a20e1c37141cb808a10d410589990afa2b0c0e588cf0416188446a891d17d515f61058415082e267c01689528397011421a89990afa188c31085ef008a26641e683d90416189431183390c420d1c4d182b702ba072c015853307f6110c2b689a08afb082c19c84c50c420d1c26985530aae331c4cf89a3092a105446788d50bc622fa29dc20b00dd01160228e150a76112630c8a0287eb112436f42d58416135c26684c509a6091c3bc41d58c4615f46aa404594520fd41e683d90416188c26684d3148a284c529855f123a2944022899d0a86149c30582d50c1901161e6862309a6133416789f1008a150436485c50da615ac24c872d0c1e293415f85bd03a9057646688c90bc622f2037c02b0552057403780fe8ef329244c387789c2b29442d7c5570b5d382630b8a14945314ec5148d958c26386a628c6210c8928a6704853a944b27d42fc8341068e281416f81f1058623122a1c0350a85271630985af14a1229659e86448a7729141fac3f50a9a082c1238be50b1235742b78a4d0b5e292429d88a514a526be51486c88a7714f429d8a1a914b164c2ad862113e229442e58a550cca191c1d686931406) (ReplayFast.packedGroup 6 0x294451089c1037a00fc0a9805e88bb291452a806f0b1e081c00a8625067218841a385710d220ad4323845d04e2280c15e8a5113e229344c2829304aa1eb223dc77b033e1d8a037c06f14a90f964a483e5146511762b885c10c8e09c42c741598ade182a038c02900920564038444b88da123221dc43b11e6214c0d08886846706d41194449800e308221dc43b034606a4426443b907606bc44141bf81d206fa21bcc9b164e2f4221ac30f18b1106e28a86fd08332c9467444178d8a10561aa839c87f70e5c08e830f18bd0fde28a87070d8a36721fac281149d0fce30083f188ce137c28886fd164a1bac31e8639093a0cb41fa43ef8bba13a437143eb8c961bd21f4c30709ca14545e2806087cf0d4417e83a087c30e2c2de8bba80c30d5403043d98c962b6a1ddc38f07750f5e1858bb087a706ec64b43c58a222ee45e643bd86be31f21ddc30b18bd0ee62ee8de085cb180458742d595aa2b1c2258a9885a7325c163cbb917850ac63228c8085572db467a42a989d2119c0698cec84d318046504251837618fa124c3571791091e5e283a0842f115428b421399722dea107c30b075d082e27582098bc22d52100c1790cf21af403041fd96f6329c398418986ee06220eac36503a907d63008b6b09b10756140830b056d074e140830b071e0b720e5c4551795071e53a8a78838b18f40ddcbb90a21057613f8d0082b70e4c639415589f2147a0a8c3991a6d02ee25f83a48163191456740918c022b6203bc28106da06fa03acb7109dd01ce1878ade80cb189c32240638bba353a030c38107410166293852d0b6501162f6847c807732cc6d140238856153c1e28489090e18c4357851b08b9007e27b8df6802b008c51983d9008a2cf4105803b18de267400f8c030556280c703855b07b22eb41f883ef07ce25245228a2102ba054400a81fd007e29240328535094901166288a548077082c00f8559098a1884269803b0a861244700864514a900ee00f803b18c60fbc5048a448077280c00f803b07de122c522403b803e0f645d6803b148a122c31088a5141500ee105801f18060ce41a382b701e201d470383d914062524465857303e227c201cc3631a99008e01c80450046007c2ac820b0c4a135c1a684cd098a01845138a0718462f9c01d40458046007c703820b00c200e4022844314c50116503856d0aea00ee5868a568073007c2298e19007231b2011c03b08a6007c7038d7300460fcc611856d1286110c4a6402388a61334262851d003e114c70c8c6d0072011470386210c8a008c2ba8a7114c1011600f84531ae600ec1f48948807b15b4526403b803e114c70c8c6d0072082c6b9803b1c0e156426684c5007a308c2b6851d004500f602e862509ae0d3426684c507fe1c5c5f38a2514bd00ee22984cd098a147400f820b1566007c26284d700ba114c2c0859b0416188421d8c6d007219144a8803a8073007c2ac8039041613142698c648077234c20c896c804718843228a6b088628c200fc03b08a6007c02e80591846008c2008c288047008c02c8c23003e017401d83d9008a28544fa80190a7a105401e83bb0d921b44334806303e2281448e8a5d0b7e296c03b856700e501de4c4844714b501ce50a853d08a6014c0398a5b0b26193c2e58a5f0af60f4a039c2671c050116011801f0076114c21a83d90416189429a807313ca07d440980450e2209442e28077083225644c382b10a4e25e44af81c480ef0164611801f00ba00ec229843507b2082c20088c680e700ec011801f07b2374c5cb8713102627c2011c0911491007e011801f1846250c37d8229141a153401d8453086a0f64105815d130e289c4ad853d082a084c36686a70c4a188c36a81cb1455008e00f8a21004601dc03940918076114c10440778b5e189426b834d099a13145248a510aa6184c70b4073804600ec229843502ba295a011c02312922914509804d041601cc38e8a4c80e7293401d841513e2188c31285770a66155c01d8453086a082c262862109a601dc0f988d5091a01cc46740778c4618942bb85330aae00ec2298435098a134c246807714a211ec4964077940614ec4ce40238076082c2c980231296250429a855d082a01dc49b83e10e6a1b2436686a70b42111c49c8091127a098c62e409183e6193c49f85d91c1501de01d8453086a0ac422389388047284c0118557148a134c262848d007610542ae85350b26114c21a83d90c42294403b83b9135e24ba03bc47b133a14ec22440738bba2942011ca450056082c0e48245003e008c015820b039208a426684c50c4a135c1a68be70a6a00ec20a86d50e361b3c39a89c512d500ee01d805880df1884058403b9c22007c01d8a2080b3007c510404583ea00f40aa403b807616fc526403b9466016401d80450aba01bc4a48073172e01dc0378535003e0f6450181fd0b0a1c442e280911436155c38b82490ad22792048c3d9003202ec528855705a901de5198059089101ce2ae853507b21c4c2c281fd1405016601d804500de14d41ec820b00e61c4c3888b970b8a247402c80771282253c1098541126e024449d4077923a2e5c037853507b2082c03b895f13ca27e4109854112aa2644048c245037501de03785b9172e02442ae85930a6a0f640ad81f5007a074c15f807682b727944bb821300a6301c4aa40918a6a)) (q (ReplayFast.packedGroup 6 0x320c1d2802f072e16fc03d872880df347c0378b7c88431ae421046c9814a1abe2de8455196106ee64d845503751aa664f8caa889f11542018bd1015616f4227452d860e14b234ac3071ae1030e06186948d4f0e041a98bde8b8f171c655469580aa04ea349c4550b7a2bd2259c36505021354342426d85020c34259409b84da026a348c6431b0d1a3619e8a4e8d0b1a0c3a184d91af217e408183ba882f105c383466986ca11f22eac223025901860d580608b170e4c285868502b505fe0bf80f500be01bc2c580530ba906762858d45033911c6264847101de279c5994549885a00da2a3c12316fa13fe04a8099001d0d062a48547058905860c283331a6d009e03d816115f6009c007405f8a1611b427f816f032e2ccc02f8d45068230ea2cec21d0b390b3630182cd0d5619a2331c3510bc2198c1d0468b8a16056c1c98b7d1a3e1a16037819881ef141423685ed01ee1242340c475025203845b246758236168a335c39913ce06522a8c4e30cae2dea167cba1186108161b48393059d00de1bb8505007a062401b82050796154416245a38726168c5ea46698e8a1362333cd0b088e35ba332c4f70c86147a331c6db090513465978679189a13445a1464f8a0e309a326cb9f001e0f0c24746258bda2d7a00bc01709b5186669c811f184e11b415ec4ad0af60af230bc6030fa9184e35d8d9e8a5b06ac29643c18782350a2fec64309ee199a030c30700c117be07b8b308bb70d5c6a945d989ea2e9a2e4c5c917121d1466f45d58a16330a2e5c36517d9120e24184b70909172625b86010939171e39d85c58dd237f22e1c21914f9170627b86368b7f142409681988b67138c647458d86ee16320f6c3531b9507ae0f58a8f03da2b920f5c1eb03e22a120fbcae103ee2bca07dc00f01f603fc0498dc08b630dcc0c345af8e1618ca2d1c4bf033116861a88dca8b3b0e2c59b4599899212522cac1b5053d106619184190e61164e6528cde8b0b0bc465b458185fe2d5a2bfc3990a8515f61ab84e30e050b66280863685af0b6416b834e83cb003c1118bf718ae07922bbc0bd0082193205dc0bb0331078631881e08aeb14c42d9448189d6035c240456d89c6177c3938b7a858b0ddc58e4003800e000c09d4147817a0b140a381128ad7145466b86fe85e70e0c1794569835a1c121f6c38507d9082e06b820a8acf0bbc5a7444b835631fa1ebc38f07ad10a6279844a808b0dc402242198432358a012c429004915961788ca28abf26a45f8423586fa08d22aec36f13ed156e0d486808ab306a450042cd870a0b3204dc37716be16b404d86a918de25fa2abcce10df9154e07586a88a9b138c3cd4247848e14522a1c6211b611506175827f1b7909564db897104aa271a268c5d709a1122618684888a7b0684030453b834a27ca29bc27f1b4114d66e286ba87db04441f6452d86aa2d6463f44d7965e345a268c0c9166106262828188899b138c6f043318b7a02ac19844bd87021a1c5a683e6897705b420184bc85670acc19244a989c61452252c5ed18a9122e22b87e48913075c5d844879bfe1ea223fc50f106e20ca22ec4550fed111608882f10c0a0e145a344419656063a219c0f116610ade140830f056d107e20f84bb08fd109e1cc8728844b08942cc43e5821608e21efc67d04ed0f7638386c51a650f2633786ba869b0d4c678434b8bc21b8a1a3c687171a2f0a19cc0ab1a610b7e65386fc840f0da427c8c83040e0e92167cb33188e162a161c1b515690ace5e28514845f0e040d58307199a2c8c03042298882110c35a87430c71081e5f7806f100908061aa820083f3055c33a83a083df16f45de41bd8a121ca459a8198831b1a140c7414f87020d22038c56f0baa14ca035c06b00d2003a037c07b005e2cd202fcb330666061a026c2b90f6e1342021c4f70a120ddc1d28c831a921ca40cc807b166900fe62683c905cd00f601984330796155431b40258b2a01fc204402380462a7c2228b028047110c2238a9c8043119c00ec4e919d9005e00b803d00de007431184cd09a60b3c707401d9852005e01e858100de295400a8021003a086c01283e513e2280c00b8949002a0d2c26b834d06721334262834709a60f8c4ed8a51142615542e380230db20acc4ce8a49049e109c148822f1165005e00a85810436252400a83470672175c15a802107be276c510801700be06f401f868b0952171402189aa804b00f42c0806f002a007410d88cb00430054010814f13a5008600a81f903e6273a00ec03d00de005419c84c50c420d1c26981ef003a01c41598e0f0be6303c247401d840e053c31284d7099a0d042628621068e134c16e8a0313e226ac16080430d262e8c010899d0b8e284c01282290b62292400e8427033227043f2889d1c1a06340268bf91309081e00a89da83df01bc504803c829f07e40f789e2807b29146bd803c80bf280c1498a50807f0d1c1a082df140627c401f8a52807b00f44a4403f83d61a3201ec01513b62914037858f040e07a402f803d007e053c529803f029e29441a3834105be005419c82b5140627c414982c31225053e1a0834709520b74422403f802e280c5288a21138206f401f8153029d00f65228a550c421a44323803d04e2243a02fca4500de163c0f480150c460ce4310834708ba0f7402f85c70566363202fc0171406) (q (ReplayFast.packedGroup 6 0x144c37e8b251a7a025a1bec81f104e02ac27081ef871607ba179c3530e6502ae6e480ab036234f428587550eb20bcc3ae412f86462e3409742f385ee0df430186af193602943a2874b032e1aac362810316cd02ae4598d3d0156069c44788a109c209461c585bd04a102ae413881f0156203a04bc09705e522ce3e687db09c20f4a0e6c1cd03621f6c3f18bcb0f4507363b2875317961d7201ac4550fb500c60e6803500620622443c5ed0929204e42a881311c900963cd826f00491c9e1c38726909b16f43d7433d8ffa2c22012c0250f360cf434787690cfa221a19ec84d067922961c7820e910f37c428a86fd1652221a426c025109a1e643cd83ad15820c243b148878f762f443c7472787161eba2d7c62119ee14142d7410982121f522d7c5af0e4d21b61c786228b8734fc46241f195822aec0f981f10b85219e2e683ba90a712fc617454b87fe0fe42a58be4909b09cc3cd48378a4606e20fbc4d9101507ae41b81eb03ed07ce56881f3157521160b98b3a906b138c2708834906f07ac54543a989c61384488423b802a0d9c11d83a890270d741ad886e894b13f425248098a1e122c6d2479b9be60cf23b0c64b0ec11de628a83051ab51da628784610b022b223b0c50f08c21604567474186ae091a255c46d0956015c61347198a022a1a37dc6c91b251136201845508991b2633c86ff1bf916c627184e510dd16ae27284df10d1169e06b8200857b047c28582bd183515fe10f857e8b0311543f543cb965e0f2a2a1c37f1b6d14fe22a87ec8a73169c29bcc670589130e099812b001d130660a89170bba245225ac4550fcd11763ee87e30d0e1f021e5c78b0f0e0c8c3c843838a4e15bc1e583fc867b009456d433b8a1e30f218fc38d029e1e1a17cc4e309be1fca151c01505450bce31f85bd192e23fa04bc38b1bc5024e04980971a890bbe09284348373024c0dc4129850e150a013c50b07322ccc0cc812913cd0096013802505a7068c3bd42c799761dda150c5b30ee101962878064804f009c137802503521f82012c0250f1d009e01280270542073a160c78f0577069c3b142a1804a19f407d80ab0f1d073e3c181a70ea903ee3ae81a70f11009e01386db01f60c644338d070126003c09186fa81f71eec01382d10fe219f401381cf05a200dc68f80db16fa024c36d800f01f6114c6fd806b07a20fe20e7c7bb039e009a122c50f08b9073e1b9850f0c8a09cc64087d50f9216cc65e879a837f0b4c3eb40ab871202ac3574181801e01ac660412f88aa2f0a013c373004a37240c2802703521e2c3c1867d0f12115407dc2c71935009e012867d0f0e1ec41c480ab004d01be3ed87e308aa0d1a012c1710a1634f40e783730cfa00941cc821f16660664056806f1a8a025c62281810b6200d4262824f069e322c63c4025839e0094285868b07260664094815b0d1e143c07d812f010903ee1c98c4706e602d4508800501f61582097c50b072606640948c4702e231145fb8a110e32158426282a0810b19146f34025804a073c33e824503621d543ae84e1057634f43ac83730a162ccc0cb81bf067a04a4097875f010a003c6a48097188a1d940c087570bc6032413f82eb19950aee1be867d0d921d72122c75b048a02943d88d3d0f9a0e0c33e8026848b34f43e6850b1666065c0df833d0fba02146a28d49188a1f8c0e087c0810b024c04284c30b6107061778536837f14fc02f40278f621abc3ed40259a6e0cec0e787171a72047c0b083731a7a142c0df8025063e1a046918b4b01d2341c2608093001e014c25a81c1048a0aea012cd39023e073c0138d391a7a06fc68681cf0a1e34dc1bc811f02c2142c012864916fa334c60340258cfa2b8c01285f30f962c045568af705821f343df85810fad009e34080e9004e341a0dfc1cf1a6e0cec0b08d3d0a16143c32587d5037e0ba418d80250c06325c3a286590f961872012c1710a0a2df467b870d004a16ac29c41bf8faa0bcc1b981be85e725cc2f987cb16020bdc17887c0839f073c1cc8d370a1e09bc3b041cf839e09cc3bd82cb835e1f8212bc4570a21073e69e87411a8e34e40528769039e06bc3b68771060a180c64b82f30e8a1aec3558733064e0b2a0e7cd39014a34dc1bc8d3d0f9a1ec43018c9705f2073c3a287470d561a7c12b47418d1e1cd63bd872d835a1d8a060c12119d6370c144860b08ee14bc06082c482b30a240ac4575936a01f4295c34f054a31e4162852b0ae90306012850c801b00340608c6a8e53293c37e463583ae0c546d34431965210c2290c6350a41187e2f0861e8ce30e64021466385fa034c33141b9812e003a0dbc1b703721492089c113000319c400047278b56169c299461384fe0bc45c144f58732087c1b98717017619ac4f3811b189e2cca05dc11501b602ea22dcb290c25005e27a851b08b6005a38ec55518491c6e1998a108e2f0dcc6a84715863a09d233ac4ff1709194e04986748a4b194c292471389c6145c5c68cf4848708ec121834e8e23180c436470b86c2171a37dc0e902c51b6e07380970ac1188e3118bb28db30dbc2df46d593ce2be204cc099059d1b4e2f98ad68d8f2e143638523012a04b433546d1860615b2259c30b09651b3e13182e28d330a046b345818bbe1602119cd090d3208ca366c3bb1bae0f5a35cc0ab0b3b16f42ce45bf89f2) (ReplayFast.packedGroup 6 0x106e6918df10eda06bc2cb841b0fe9165e691876d035e37c41c0811f029e022c69f85f905d2165c3d746ed87020e6c287875503622f1c26f83eb0f691b8636887bd06ae18540d881af0eaa1db45a5889b097e1ed459f86a90f5d18163028d968da30e6c28780b90c9616f458846b59be20fdc5e383530ed51a4e28286928d671404349c5ad0d251ab628a8cef0df918765ff8bfc896f181c25b894687ef13941fb449f8bbe187439187250dd62cbc24f464d888a1ab46d6403989e236ec01c8d991bb10b8627d864c822f045c17046af872a293a350c335018d197e23386ef0cd9172e32f861e84b30bdc12c458986b208742e542598c06054a06fc28701be333a0a9ccaf0a79052e1c5825880b3016461941498292054c0a58a7282932a4c0a48aa48adf0c2c1408acb0b1235742b783d68cc30e346904327864e198234ac5ed1aad1a4e1b88b988d1b17e4177465583ba30d2065c0cb022518ee11281dd1a8118d62d4871880630ddc2828cf9006117563008ca3186d0abe0078b9f055d172e2de863a8b7337540be433f872e0cfa2d1c30f0a8116861a1868c8b2b1a842224541850231d206bc0d70a8115c606e80ed001d15062f085408adb14145a58cf319ee31dc38645698a0e19922adc50702a9151e3008b53171632aa29bc5df06ba164a292c6010dda2d4a213c36306c21ffa0e1c1c3001d0aae1558ccc859f11b427985090336109c056802717422bf41674513860a0e7a054cc3701510cde19b8223136912de3788b52815335e46b784d9017a02a430181128253087c1ca8128880310042b883f8807f02f401f44a98206193a244c6050ad912161c38607021a12dc1a4446b81561faa234c4fd0bda2782206c7490dd21604288410d928e0434234420f86ca083a1a2c731081a1cda197cddd10dd0b5e11182a2858b17544c640ab815606fc3fa84e10362106a14bc32f052d02ae05587e0848b1e8c277877281570d1412285050c4213840df87f506d205bc1628b7d0b1a26d403e80ab07262dd42c089a905ae11ac288826b0dfa16e46c240ab89c206fc05587f488d70edc3dd4245858a138412285110dfe2cbc1da44698c0e3392162c4e1048a144413782c4815702ac3c744418192040c2d14345888211a427083450a2911a620e877b0ad21bf4592826f186e1eea220c1ad0ef510760df87f48483090429b43e58c021b42102c94704090b7e307809081570e340554205986e22320e6c6011bd106fe00087ea83230d8435440018ec611540c88000829b0d4c1a8879e800311540a68001083a009c69e850b004a0f946a481cd09c2081416f8bcb037e1fca1f2c1ad09c20f9220ec581029a1074220868b0fc1110601284e10a2e0d1637f8679068910762878645134d0f961e9877085bf0f4c3d0421b81a6178418183590b29080e37f8510829b1d8c160814d042d076e0eb821a829b1e3c28787610b020b7c1f286fd16522f4c000850f0faa2c9426c85f91a1616e45948d6f014a35e4081836904e220b40ee81db02de18845ed820308c22afc0a68a7a87cb1bfc597802507690b7e37f8679004a0d12151c39517d903ee1a9883a80030a8c16f800101f61d7469e850b035a1dd43e7868b040a1fb465a87e685471eec00082a305820b7a1e0cd1f0c420da40b7838f0312211453443b789c206ea16fc2df0f66000416f83e109ca1e543ba868b086e1e221dac7fb19ea1ea21d9cd3f11d90a8e0ad80a505450ea640c8cf510710df607280f9001d0d163bd84ef0f510b7e22a8519058b0b7c3dd42af89fa0f02151c38b0d5d09261c38c00842f138410b424786e620da0f7c2af054507b61ca8634832306c434a41198232151a0c4c38f0b95055e0d384a8828f00943fa40f7872a1222068c37f088102ae0d383e4812f00943d2401389c61d02000c0130002025c0d8875c812f004c01280010d261eca045c4e506aa091a000c0350001004e22a8001815607bc0098001012e0ea404580d106fe1e6c30a81ed11c5034644888970e261e6c43f408b904a0924405400180021ccc00940018002004c068837f02da07bc055882109c2168428b855b15ea373440d86fd0dfe158c2fd80f716521b5c3728823031e0104201818908d21ad2000c499015607bc00980d10d2a0dfc410880109c2373428b855b0dfa1bfc3838b290cf21b140c78b2115ce14f405e8041028e006c045800081a3004c0f7809701561a54405401383de02ac4838013121a1c4c1be401383de207c04b888f071a02ac48384e10a2e1bf4594818f020a041c38086730dfe0d145de8563032212642fd83b510b20b1447e83030dca1b5c0b684e10806029c2dd81890d6a11ac35986550dc203441db815700261bca162c1ef0156025c48383b510b2223c1c684e1068a17ec40f85170dfe1b5c37286fd1652063c0828107177a158c0c880f71212062627080a70b760ecc20e86f30b36021c16281890bae032424243b589c2145c37f867909de0df63cd88e083df0df40558695012e02ac0f784e1086e22821d9c3b5076614920f7c0ab03dd0df61be8097015610dc28988108d4f248c67a88e883db0d4c1838df4812f025c055879b03da1a9c34a88208d4f02ac349c6a70f4907b605580970f361a4c27081ed012e1cce055869483db07b440a4693812e02ac289c4e10d25025e3ed84e10156))))) (q (q (q (ReplayFast.packedGroup 6 0x2dd4146805104de030c1b2802305021b440938d831b123604615843901fa1edc6254023851a014413780c3016212645d48ac9091614cc4e880570a96008a061c3ad16ea02c424c850f051a0144628846304de05c4061818904be310c5db82d481870d945d480c313a22e1402b842d07fa2f7416a40c3975229f40018ac11b062f64061813d03e21d42072c2e71bbe1eaa058c41d0fea1bc414680510a1e056c1be840b015a02bc1d480e5091602c21d4c365030e1a2c3b1437d82b61bc41b28187028e0a34028850f08a6102c05680af08c6039428c86ff0cf22cbc267837c81cb357c1d480e486fb1d943af84271955056e0b8850b051a0144378814702b602b4057837d06ca061c299437d8c420df420d40e581ca003a299c7631be2145437f86790f520ef63f883bd0ef5121638c85a90a65102e0ad86f0875311b46b4419d87321a042c889e715f2067212bc1c50582014212ac4b70eb1089e12b87e4840b0444548405180a21d8a0e5c3a91065055e1b288a480a300043788157038a1a240e5846b06ca143c102838f061601443128c0480a30814185838f039611ac1b284990a1e30141858281071e13ec1b286211aee17b44f085a503aa0ad436686f703fe074c605800900a2089c12a8188840b121444e41cb812e1e2a0d9c6fd164a081204bc4df039900063fa81f702ae071404b81cb0f1e068c1c4816d0816000418c8365004a1dec69180e91a0e021c3fd87a9043a06ca0e5c1cb012d167e69f884a889f1b2c03a84ef0d921fca0e5c157038a113c0e541b3836633d222bcd3f0fad06ce1b0859f0365072e01281cb042e1bfc5978acc8397102c0008d23004a085c37f867910e9025e0fb815708ae1a6c0e581a30d721dd418c83651a460b4407487e70fda025c1b086a90f9e0a0409288668d7315e40d180250d721daa365c77d0eee1c2c3b5469b8d36115a0e5c1cb08ad1a6e0ab8025086e069c35c8752892f1e04385878a88af07143c7423788ae09420d9c7310e72125c34d827d036608da055c0ab10551a4e3f685c70fcd197e1b18d31047214545c7803e8c5f1e8c38587dc881f138c272884887970f2c35e40fb978e165c07d43f589ca137c421433989c6137c45641cf9b9215e469741cb886e055a0bdc3890671055e3d6812f82ae07140e7812f02f6138c1fa857905a21e0c0b687b30f6a072c01282430fea1ebc195865f081e2f820e5c7b303961e720bdc1c5039e1e0c271817b0b43051c262c5570a29090e5a584c501d205bc18c8365071e0a041218c4a82f707140ab81cf025e1e743c185a106320d94349836102da138c28a86ff0cf22cbc26a817b0c5e09f4140822d0f5e0e14328469385a21db22d0c79d06c2171c3da412f839e055c0e285a10f6206a40d7883d07aa15e4449812f112116860e786150f6100fe020803f02f107de0a38276839f055c0e281f7039e1ef21fac78303461db20e7c1cf0f06068c691876c839f1e0c3de83f51a460c64349838f050201140e743f59a4612940a085a10a2a1bfc33c86fd16521264012838d1a7e0d246b78d790bf2010408183bb10ae240406588de83ef055c0e283f503ee06a40d1890d1a4621620fbc88f112e06bc0fb45a189ca137c42d40cb86be377c04481790036032a1fbc5570e090fd60e288950f7a055c691890b10ba0dfc1fb41f79a4620f20abc7ad038a055c38841cf839e13943948514839f216c3948dfc82af073c0fb87830eaa0f3c482838f05020c2c52786fd02ae1ef20fbc78303ee1d541fa8df10a290fd61c686fd16522c945e9863d1af217e408183bb0f5d07de44d816f0f0618841fa88231bfa1bf459281f70c06168440e43f587ea37f43da43f58f0605bc31086fd16522f4c1fa84df1202168618585a103110fd637e878307ea0c2c36543f58d960e3c1fa471386a61c0a388c1c50de73724378c50f07b107160e287ba8da31bb44e846cb9a7e1eba0e2c1c50f911a9e0648b9a835b1d5c0d6876e899f1fec3bd84cf0fe11a2e3fd877b1b161fc230ec6cb038d0fa622b886485cb13940b5846704520fc20e2c2e507d2071430e83931a1e13940b5850f0c8a1a3c3fa8c370e921ba42888745171218042458581170e08a423387f08c3b0714272816b0c3a0094345461d838a13940b5861d0d171fd43008c370e8a1d245c486e90a2200d412b87d90452119423389d70fb908a6114849c8c3b1e8c1c585bd19361d1c34f8d39014a304a0e2c1c50ef60e4c5a584bf144507163b98d230af224941c5861d004a1fd401a860103891876074897b097e2cfc69185791a0e249401a861d1a721fd428886fd0dfe2c9459789470d4e247a172c6d107d20b9218bc3931b0d0b963b1877b062e1f84235868b13a21fd405c86ed0c1e16f417246ef85f6338a18bc3170eb60c5c3b986ef0fc6226c69e87dd196a1f32377c46b0a060e2c3fa87e3113625ec3ee80c907dd0c5e18b8762830f061c0df46ed87260c2c0288d348dc3183c6da431788d6143c32283170ef5061e2818bd50b16061a18bc3930cfa0c5c13a404d965e19e41b182e7189a18bc04380c90b360132368c38b0b7a1d8c27281ad1775181617b86048d27183c3888ad88837140420d4597835e0fda20dc5ed1aee11b416d872087d31b443d686d10dc20e6c287841b0eaa1bb40d8846b07d20d4c3b686930f39) (ReplayFast.packedGroup 6 0x167c2fc82ef10a10146031805706e201441aa84e50a2a1c1c3628d5305d21bfc33c8b2115ce006c2ac80790dfa2ca458f80bd0192040c02080030282105c089849900ea05e2028c4e50a2a1bf4031800300a2023404f889880a3015c03184e50006014404f8dda80a30dc43108281061e0e5409f80511ac205a2031c08b005601cc1fa8062811701cc015809f0f0d01d61408395056e10d432a82dc80e7022c039837f000601d469986bb164a33a464b84d910e61a34430407380e6022e045877709be022c04f8003071a0d2469f82390bf2217c08184348117022c493809f84e2001a045c4e5000605041c68d3f0d5a022a046c281061e1aba045c4e50a2a1bfc33c8d3104720104065407589be1c4a039c35f1ad9015e02b876b00e6015c1b185c70f4d01ce02b87aa80c70e0407d40578ff620fc3f883610ad5004e138801280a3075c039404d86c6171c32f40078006004c6918007002637c4001862106e2013469f87d4809b0a04187808a8027004c00185790b6a121c56940138026001c015828d000605046f8806308f203c402885150dfe19e402683650632358414080750f561df43eb80e500ae0e14044808d047234c4087857701b101d6146800301e20d9418c8d61050237c428a86ff165e11e40a080751bc2175c4f740759be21dac3d083850cbd01366f885150dfe2cbc33c8479051a000c0a087730fc6027c5a1865f0bae0e14026830f0f9901460018df10f221d9c3c0878700ea0c643c48be3165e01342eb805080c737c400980070006030c1b2831901ba1b2c28a86ff0e0e19e403187ab00ae03246b0828108ad018e3658df10cf203940438b2f02da0d8c26a8c4d1ad609f414080c90b36072c076844f045a1a4c35b8439070a114c03140ed99521e9a06ec02b02b5022e09f8d6080a32d0c6f0883a802701440098003148615f41598703060a03b2028c003002603a41b7839b000e00ac028889b07360372028c2e910f20a046b0401390aa37c4381802b0ef21dfa003c003000e0c64009808b094a348c02885ab061e34fc3e6405180a2000c0458d2306fe1ad2028c0030026022c2528d23000e0c64174802b00a1022e001800706320cea009c0070056004c0018d2306321fd418782e901162fec37a408b80a2022c2d581f081170dfc0ef832501161b0c2e2886080a30fd428a87070d8a0c943c340138006001c18c830f05d200ac3fa805103ba226c0f380130b6207c628a86fd1652373a009c85506fe0344009808b0222218a0f3c40f0a2a1c1c3628a4b0f0d077e5d7898283bb1fd417c81dd0a2a1bf437f870716522cbc36289831496248449183b911d1077619c85150dfe1c1c59786c5149622a44518cbf110503b61a988b881bb0f2c19240518a9a1fd428a86fd0e0e2ca436283251182260c43d40078056000c287816702d20374076805115b619143108371027e001c091828303ce149c2b989df183101460018169168207743108371027e01420eec50f0c8a2b6a0e5c7b70e3a0ae209fc28118f607242b84007827e001c02a861c80a31e5c0288dfc80c7018c3e841c982ea0b5a0e3cae30a29031e683857918a635fc09f4007983229fc02a813f03ce001c62b40c38c5e1f8a015c3990006030c140811d07f60c3c63d8c0d03ba34dc59f8d3b099202b42b8815f018e19ac0158c350571030e1cc80031a6e02ca04fc2450fb5014637e8b25192e1e4a001c003051a0144287809f0c22030c4df8b508187000c0618146813f000c146826f00a10176235800306da0a34028821f0a1e0174322826f028e184406189c90545017613786b28047032402b400380ba000c23588350a2a1bfc59781ca80071bc41b8862100ba06fc001828d00a209c40e38281061611a44df81890046088c2248d83013e2df20e3c0c3083905e669f88ea8163149c294863480bb2b6c287864500ba02c4146805104e20eb423482810166143c32285ed051a014405882710d2a118c245858f1081056e24b879080bb143c02e83d88213140c2db855c80bb2b6c02e830b0502143c1b2828d00a23144138856f137e2b0413081f30f31017602e80b381861fd202ecadb051a014413880030a1e19141d6850100ba098c13380b3044a32640e481c70f31017628786450a020eb4628828d00a209c4001853302de164457c8d1f0aba032408481f100b904261c8836504ca096c0ef817880bb0a1402e8ab104be1d8c084815b088e2a5a12fc5190dfa1c04594867304be340c3b142858f320a0e30e8a7e84bf21f43c98bd30ea107266be81c90a4e2a1a0f8c50104e20a044f085eb0bce07c4132863a83e30a041c8836507ae18244df89cc82f30a141128484821304243c7415b94b21e3a09ecd8f0dfd049e0ca81991822291a019ca470066214a07ec4990dc1030e24c82de81630fac324400380062b6a02bc35f09ca05e2011c28106ca09840e940038ed2143c325850f18a20a34028839902e20d940018023015a02bc12e826f13ba06644e884c9097e191429980f90786221a001c50f18a202c424c828d00a20e640b88023015a02bc12e836513ba06240014023851a014413883ad16ea0a34028826f0046143c02b828108d2191202bc0b109320a34028826f06ca008c141813b00aa226c04e800317ea143c64684cb0c1e36a456c8d05038e180c4624023875a)) (q (ReplayFast.packedGroup 6 0x71426f806301b31c9c4a3884d0c7d031e05881510fea18042c083f0816300cc063809f0d1e02c40e280cb8002143c2f986490bc22c52063c0b10066027c0e2850309be00043fa84670bc209a40638bd501920074371838b0f79031e22e8cdb0f61030e26f834704a21ef205dc5bd0f7502c6019809f01621fd43478d39014a02ec3d8859d0f4502ee01980b10fea34dc1bc8d3903062df404a811b1a3e036c27f809f038a0d440298cd309620ba42fc8d1c8163347c064809f038a137c03987ba80c7018c3a1409f8306027c08a86d50235027e1cc866b0332036c05d84c90d4102361cc81710c42347c2828db906ee26d4111852a80c71b9410440338fe200cc04680b10df6071406380c300c6047469d809f0bf21fd46fe8b9105c9031e000868f0f81018e00080630fe9030e00087c0816302341c08596811b023401984df07c21db2055c3151a4d02360a887f502a200cc16f808d0ee6137c28a811d1a76119c37e86eb164a027c2fc8639093a110c1f8409f86261b3a046c033000233643b740338fe21dec0198871013e1604046409f835e00043d187c10fb6324433c86ff006a144204bc68f0fe901ce1c5834a806737c4019407180021f22031c0630f7d015e69e87f480671fc43bd8071000206bc3f0807308a61a3c3fa846707261fec02b811d0066166c6b587370dce1f242f1848080e700043e483470ff501c63bd81710002188428082cb07260dac0398d3b062604740468453091600cc2d285a9047e0d3c143807117fe09d4080816480e30a1c245811d06260dac13880ad04c61e6467d806b05c601c4540408d8002144437f86e50d1e1fd410587c880e71dec165868f00e61fd2042c76f05421df203ac5b30ef901561788488808b0bc42ea400799360d4c1c082eb0e110006003800109ca137c270804500ea0154042889b01171d7c0d3878a810b001c00084e509be1384022807500aa074203ac46b100e226c41840558002015444d8df080ab0114003800109be138c26e8df106de0e9403a87f302120a3412b80e10b2219ac02a86ed033a2fd413883170162277c0428796808b000426e8b4b1be100060008045000e01d40df87f508d611fc6a3889b07e61d7a03acd4711360a3412b8dc9021206742c8800b015e34d43fa866b020601d43ad87cd1a5a1f7203ac1b104aa1d7a019c1990066049a032c3530a25011600082770002143c32580451a4615e42da858108c2121c58340458002001c6978045061e1a62022c007000234bc1cc8d370c1e1fd4287864b1b690006032804500020d940c387f5051a095c287808b0c8a01d407e408b86ca061c146825704e2359431083171a3e35245be80e10cd60b1409d855f00aa02c44ef8799010b0eb40f54065800e1cd4000c36506320004022806518e1015e3fa877b0faa018c3f840018632143c02b8d23010a015c0008d230f21015e18c828d008a0e4c0e28d370fea1a64287805700e61f543f883d301e217b42c089a5091501ce3bd87d500c7180c4a3874517120b92022c78f0003001c000889b0316018c0e780450352069c0398817104e20bc41481bf06c202ac2ee859280e7001c0008063008a03a444d81a90fc61f743d183610d5217743e68593061e150400981f68003018c00381a903460e34287818b08760114437836102860a34039812f000230dc15585930e9205142eb85dd0dd221a428889d507d101ce287818b000e10ec0d481a3008a21bc1b0814300e61d0c3a48b2f0dd20cbc65584cd028a21a42eb89d5044d01ce64b8cdf09b2217c346886a80c7011403180071136069c146850f00e6095c03a87650ea61d7c0c8875880eb0e44322820e80e70a34287800700ae000424c818b00ae03a42b08579143e0d9432285b5090e320455080c71555018e003818b03a20d94022800703460a34287831900ae04bc000838902da1df43b58ccd06c208743a186510b2609f42eb85dd058d015e18c836504e2191468a4051822212da022c0070576001c69182d2800f0144039828d000e07140228063081e015a022c00300a20f5402284e500c60a3400381c5108d01161468007038a018c0018051008a00040d9851480e70f540014063800601441ea807480a30a3400381c50002018c039833900a101ce146800300c601cc521883e80c70a340038001038a022c031812f0006348c04b88428117000c69180759be20a34039c00702f604ba031c4e500af0a34003800100a30734097402b86fe0f72009c36f063601d400a8c4a800f00ac2878645000e004c00189ad101100ae0018013094a011405940138056015c031801300060144074836f000e0c6c039808b0c2a227a045c02b00a2015c0098063000e0dbc00180e9063601cc1bd808b06f60f7419c85148117222c442888116b501d618d836f050211bc0e48c7b01e6003a039c2810b9a03da009c051013e004c061405780a2000c06580730006018c04580130a2a015c03a808d0df901ce001805100e6032e03180130196290c38940cb80062aa428a86fd16522c941c683491af217e40818435017b325c3ea409f9a46000a039c00300c6004c039808b029e1a3403a408b89c6137c47c40758afa0eca039c00315520e346ed868d0691018e0018d2300a300ac03180511111015e26288f080a30144031884f09be000c1c683490d5a) (q (ReplayFast.packedGroup 6 0x8c0a380f3000a042404d84f505a2017204dc62102de051c2878005021213d404d80710dfa071c1f582170f8501c60a38b29164a046c5a88cdf0f09008e011807105a21d8a038c07102261d7c26f8dfd08ce180435686fd07e20cb437582288227051c00284f500b9008e038802302260512011c50f0c96008c038c1090ec5017602e810f0ebe01c43a7405d95c6145437e8b2500ba001466f874e80bb09bc0a340238e1a33dc2a7828d0bea1744297813d1bfa1bf45948b25004600140a24023828e017410f8023072a046e674811a828f1eec05c85bd15a9031e34780c6828b33643ad41438cfa00e209fc7950d5904f63e28cd90fb904be2d08004825310dc3dd41278aa6001208dcdcf0f0d04560d4878481cb0db418781c901ca0a046258c7b0385044e5d2800482231d6c3ee81c10f99043e33e80048213051c002410192de1dea02ac7fb00aa1f5207dc0fb0ead03f63ea82430f9103ee2a8876481ef15443c840f380061d5a077c78303521ec2076c04d01da068c40140ed809a0714406408d84fe0232072c30f027d0386181861e80470dcc01140d58a161862009c0e90025032e44d8108818f0da40c3408982e604a202ec1710afd014e0a0805c809b0a3412b4039828211aa011c16f0b5d00360b9800c803b15ec1c140058f52001402980e1034613942c085170dfe19e427787ea800b014c07081a309ca001400e838d0d5a068c27287f50072008c6af401d8fca014c070801d034613940a080890346139402640898cae2d7200ec7fb0002007402980e1018e1f240d1835f09ca0504065851501aa1bf437f8b29164a19e46ef80890152037e13887ba818f001427e801d06d6000467d87c90b1e014c070801d03460d7c06f80c681c3007400282d10ef5037e0da8583156d031e0d184e5019603242e1838d0d5a0c4c09b88dc80d701ac59c800e800b1ea400287f08143246c0da88da80e3155c6fe4005814201c400080050a1e178c2f980c681431fec002c01d0142137c002800101be00c468f80c90f1e1f242f080e1063a01b413887bb0712161437187d50e5e1fd2070c7c90bc20d6468f80c90f3206d41808b770faa0c4c57240a18fca028400087cb0be6143c063c6451629028600e80df000a00043c787c90916347c0648b7d010e028406d84df0a221bf437f8b250dca031c10487f50fd61e6427f811909b20f4c18e85f903b21f5206fc0050002137c06e85150dfe19e43e48d930ef50376169878e8197068c09e8514809b0e3402640c78bc20c042c185cb1a11030e2f082f10c9902c61f181fb18c102761ac81b5013902be0928b4481470a5c11840a189c211641d882030dae1b9420f409788ee1432015c31503b500763f087a900a60dfc1a98097147600ac00e8518813b0bb414c40978fc200140d4878e811f09fc17682c880a700143c740398cee19e45948b250dfe199c28b401d96522c943334005800a025c029801d000a1fd40b0808f0002204c285811f184e17e404e853f006a0e046738743164a11543d287c30eea05ac0d78295051e00e204ec053003a00143fa850b023e309c2fc846d095a0f3469c80a51a6e05441bc863d0e8e196c22885bd089a1eca047c01d000a1fd40478053803a0014000850f0fea34e4050809d08da142c08f84ad057a014c05a8d57080e01ec5448da8814311b4285811f095a0e6405182bd00a602b4065409d88da142c08f84ad184e15ec0b88621131e10145e78d571bf20af416d8c9506660b62047c50b023e309c23684ad02e2188427e84a1011e19ec06f82bd00a6020c157408f8a16047c613817108da12b427e8621094215ec30685310812020c69c4005811e0074694808719e6001424387eb08420ed2047c0050b02143c23080a10ef61fac3d4808f1529001600e800505a2027c13b407599b21f82002c01d00ea34ec05280050f7616743d44005967e047406f8d3b0cd602bc00240758faa01d427282bf003a13ec24c800105be06bc3f0839301c20efc3e4835b01ca27ac06380ed013a0374544843d010e28440be84c90d4d027634e839313d613ec0b8862106d6030c1a78631087a0274508807d0161031e1c989eb04fe00741df82bf0932183c27d81710002143c063848d0992134c145819913622ccc5088103010236a41a78dbf0756181c5ce8b1b05262bc2072c00100ea126415f82df003a03841df81af0fc20e4c28780e501da03cc077864481e7126415f860f0c0e2c5a077c01d0d3a038427281af0fc20e4c0b8862106d617942f489cd069e088c035840108a60f4a076c28b054a2e6a072c3bf09f62694238848c81c3139424583d281bb30fc33b40cb973e1caa002c0050163132417040758162000403a876e81871c541d740b1800202c42eb876f0c0e15944a340b189320afc307801d09f6000406181c5016237bc1c9836b0c0e066431b84c9091a0efc215848b1609031e27d800501de0f0c2cc89b0818713ec2878399016206640ca84c9015e02b45cf89a5092a0f0c4f3869d066a18cc325827113b20eb40af40b182061dbc178827f0491018e0318c36811b0bb4320406f9936018e26b8742803b00743f84033813e023200ec0330162031c0e28063003a1fd434780ca803b119c0e280c30a7e09a41ae8547003a11040374063806602c42c68d390fea34ec68f80c9018e) (ReplayFast.packedGroup 6 0x8c026805100a60152020c89b00021f7c02087ee80ab0004011805480a3000459f84bf16961f1a026c0010046013403182d10fde0134000878d00a21f4a031c06300a7014c0208002809b008c0318627009a01be1b482b0809b008c031802506de03a415b804d0bae0e2c274800316de2f02031c00100ab009469187f880a70094026c00111361fba020c0010c0a1f4a012c0010f8d008e0128041006a008c103805501d637b44844041809a014c020404d8932008c02080351966081c0268627051a183c300802500aa03ac2f984c1124223bc5368588804b008c01a8041004a015627c85090e3e1c6c1d2404d8046010401a82071966189c1468ba5009a014e1ae8dea809b126430785f309821804589404596fa0ddc282816f0ae90106000802300821ef43dc8cf3040e1ed413487b0808337b40118035040e32cc3e687e319e61f742f08044804737b4011403989d214da012c0c90041008e01a80230fc2327406482d100421fc2011cded006a009401187fb0c86148201ac0010fed008e0128023006a327406482d10fe61e4433087ec806b190c4b9856c8047000401287f905a2347c06480010fde1ee401187e8804b0f7c3f18cf31a3e0036064800c8047139c039400d8fba1e1c33087da800b139c25d40038fbe00060028003000206c43b14005800600040d7877b0046000c0008005004a1fd40d48ba509ea1e2c00684190f210036002802309ea0032011c023038a000400280251bda1fd2011c003000200140d4839b0a1e1c3c0778ba50cfa2b8c0dd8788801b000c00081a9000a0e6c287870f174a1e2c01287f51a4609a408a4001801a000c3968000801b001401a800d000a00e41b381c5004a1fd401186270a1e191464080548073001401287f5004600340e280630f610036006800080470004011872d0005008e0008005004600d40018177038a0372011c005004600d613787e0804700043f0800d0ff600143dd8c9b0e8619e4011827309ca2d7c2d68039006a1f5201cc27306ce0d6c146811d1a760c4c19f8bff0686316c110824f008e021c2dc4035997a1e62011c005004a1fd427287bb0b7a16041e2400d800605dc06e4001801a008c01a80390082000c02681ad04de0002026c00303a20a34029874c8083000c020804d035a0744029c627010a34f405340418006200403780ec807300d40118d47000500d6011800d00ea00d40298763007219f400087c90072031c3fa82a90ace1fc403887d4806b01d4011800d006a010401c867d013600043e080890fea34f428580270222066c04c4089808200e433e800101121f0203ac023001a01d4048808b018e0714053c3e50fe9022e00180910072069c02684e30f0a1e0c1ae80a70fea326c3a18b2f0d0e18b404585d71aae08dc3f240a78006069c1f287848123138c04881fd0ea90246026875680eb00d40e28023001a1d6c03a808987ca003203ac7f51a7a16cc3e6404180461d6a01ac6f300471dec01a800d000a00943fa8ba50e2e19f40208023038a01d40648021096a138c10940758ca61582020c035001a0104002867d0fd600145d280250fea138c3f8878f08ce05b4028807501f90106002867d0fd600145d287f1001a0014012832b0fe900d60068773000a2e9404484f50fba19f401287f50f0e05b402887cd006a0102044c0050cfa138c3ed81bb0f6101d634385e30689010600280250fea2e943ee84670cfa1f6c1b984e3068e14443e086fd0dfe03a468386df165e0adc04385d7198a1044314402389ea0012006c77b0ff61f8403a80c70fea00340208001004602243e4402380461d8a044c5670fa90106011867d008100360118d4916fa00343b18039012a01c409683c104ba2dd2006c0230112000406387f506ee2df40068523008213fc69a80a50f760e2c2de8c370e8e1a7c60987a8811319f413780390eba0edc3aa40758046014e1608002801b0e3c1bb8d1f16fa188453483c104820032011c005021e0b44011826f000a00943fa8ae3081a0362011c00505a200945be8d1f01b606e4691862102de0e3c1898121049608f429782890c160b8c02581668007014c0008003028e087c0128023073201d41b6898d023a0c3c1fd820d1891008e01186150112008c029800309c604ba011c0230f1d02260298001028e09bc3c340238046014c00183f70211008e011876700a6000c0848a770faa014c00180010046051c43b862101120392029c0530f9101d630780910211014e03a805309ca145437f867912ea1d8a03ac147000a09bc03a810880a7008c3bd404180721d8a011c0410046014c3e4409b815a2be2020c55101e61bc40118039028e01040638071016501063c7809b0046014c28780f70fea03d4231848b0a321bf45948b251ade35e468584d9008204142b185fb014e16ec3fd87a9036e00c457540f581e61bc401180530072051c6af8d5701ea34ac3d4827105861e6207bc689004503ce378809b004603cc6fe87f081e71ea437f86a3028e09c43f8821b0f31026e0a1802280e30da4363405d82de03a41878c4b002a0a8a011c02300ba000c07d405d8046051c002805d04de04240a3800509ea05bc03881270f2a180418f86ac80e3143c3248109000a0be428a86fd139601c202ec023028e001427a810901ee0e3402e8127027d017617c86ac8047)))) (q (q (ReplayFast.packedGroup 6 0x1fec00787d500161dec27c8b4b11361d8c65a87f08017002c3f0803d007e1d0c5978035003e1fec3e4819f19521d8c21987f08017003c3ea87e1007a00fc3a28b890e862cbc01a801f0ff61f243fa860f0cda1fc444d877b033e2d0c3b1831901e21b04005816902c6124c02482151871003e3f08035007a007c3fd87c906ca0e340ea80c9001e1fd41f787f108fa226c23d400f8f921f84185803d06ca0a0415a8d8102ae00fc3a18b2f002a05d40b781730986003c3bd81d3033e012c0b38762802b00d42838015003e1fec11d87a9076a32fc3f587f1131e10a42118c1e807f1f241b2838d199a325c26c87f50faa17e4140830b03aa0eec1eb8d81056a02fc09984c3002a07fc0ba81e5031100f63f087c9006a00f401f80410c8613642fc86030faa0eec092813302561d8c0cf877b02de13e4642889b019615740dc81e100fa121c524818880831f8401f87c902ae02f201fc035007a141c2eb8743165e00fc020877b0cca2d0c3fd40418ab600d201fc7470d3e1d0c59785d70f9200d432187fb16861dec44d87f1195632fc19487a904de052c3dd403d8bae0e343e480350fea00f43218cdf0ff61d0c5978b430ef6327444d80c907de1fc201ec7f50c02175c3e4818b02ae1f545b1860f007a1fec01f87630272067c17d877b1a962a9a01fc7c902ae1f54687839106621eea01ec60f16c61f543fa86010f92062c01a8c970e862abc5978139168600e6692877a80672fa4692876280630dfc3e4803506ae00c43bd8d250ec60c1c29d8b5b00661fd201bc4311af100ce2f787f0805700c43f0802b09661f5409a8bd300661d8c0648319189a126c56240339af2040c3ea8bd30ec60c640b1403186fe0d8c01883a30d7a19e435d8b2909e200cc3fa83c7165a063c4dc803e80670d8c1d186bd006a13444dc87f080630dfc5b4402b8c4e004e3fd84f106c600d4323802b0fe2004c3fa85930a6e29dc34485d70f921f54334876280570d8c6cd8cab0f921cc45978b250d0a02f2011c2fb004500a6300849e8047180c1c385dd0dde28d41938722804317e4014811717690076103803480270e3426887430d0613640c785f9095100361e48542801313ac0d085a68007000c0068034800b002c19e40039a3e00145be800301b6002427f806704f5002e2eb86f90ffa2c2a004c0010fea00d400284f919a2000c036827a800b00043fa816f006a141c27c8621183a000c5be8d49177e136c2398465010e347c679837708a6002c00483410bea17042cd842f00b202bc0228379000a05343e482ff0025002e001803304ed00163c387dd000a1f6a004c00905d2000c00587e107020534009c39f0d762c9430b8ce680170c5413d4009806a13e400087f5183a059c004811908bd00265be8d491a3e036c0c0807f19e61414310816f02ce128c1ff854907f9000e001826f00061b6c33e80010fea1a3c01a84f9183a10fc0918cc908be00043fa81230016002454d83d100d2060405b81e300b5000e01a8003001b13e40008d1b0fe9000e00087f5006a10fc1b984f90e2e19f40c2865d183a141c01e85390c42002400087f502de117c2048a9b07a201a400e83fd0682174a000c0010046000c1c88d0f1a463494322400380023494001804d001a008c02080130b45003600180011a4a0dbc011821f00ba010402640039a4600063e4800305a2008c000802b193a0324103800d00620d742ef80210faa22ac13f82f1098e1112018c8b119be1d1435584450fa90036168802b193a0324103800d11620084455402b85a2190c39f801f04de148463b400d82da327406d80e70192321413882d11a2609bc189800d06ba177c0108cdf071a1d0c3518b2f0c5623dc33a8c7b04fa0a74328829b04560c0445b400d810e337c3a186970d46003447c88db06b2028418080a2801b337c3a286590e861b941c686010bc21b8c241861b0d621724273830107b6233400688d48007180424c80030c1e00ac3138647162d00ae6f680030002008c3e687e305e219c40ae8786800737b401180010056000c65988a70072249a015c4f919e603ac5d286470a3e132424788e70aaa303c2f881ed04f5000e6f6800319e61f8a001c003000200c4494802b16f900c600185e100a62df4000802b806209ec011849908de0c5401b84ff00ce31ec6e18159005500de01181d708de347c1bb8621072a32cc27c849902de26cc19b89b5006e15b4135862300fe30b423b84db0156129c28d88bb16e60fe42c3802a80a7191c2f98b14801b02540354003800232cc27c83730cfa00341d2400180021f1c037800305a2008c1b4827100c624cc02980710002189c48c85f30b6a24d402a83ad163101be03180530046000c1c882d100de01c604f80010fa61fbc061878c80df0004037856d0ff101be6288645008a347a031c02304de000a029c00300a6189c03740558002015431389310b6a2bfc57781b50522008446b4055800223ea029c001004601340298db9115d014e0018d1f01b62df4189850506d232040118c5105a212640b7818b00a6030433a405380060b44011836904de32040c58b7d1a3e036c2828c51093205bc19b89b510da01fc04b4025871a1ac2001cded0005008e0128d2500461f22028cc410c59013600087f8804b00043dc8023009a01543138051072600943228d0e80a3) (q (ReplayFast.packedGroup 6 0x1f8401a80090f1e004c3f883230e622c9400a8763196602f200ac0050fc20c8c39d83a70e6e19642ee80090f1e00d4183844b0ef61b6467187d4802700d4008c0091bca1e3a006c22f0fe9002e00286270c8d001600587c90bbe00143b1830300121e3c00e877b019a13c40068cd50fa9003600587c90bbe00143b1830300121e3c00e877b1a7a33fc3fa400b80161fc4004878f000a1d8c01a8bef0206004401187d4801700d400887d50016003464987f4802300243c78365072600d44028bef02e20a041858d3d0fea00442eb8cdd1b020ad4096808103dd004630080050ec600243c7801d0ef60d8c278862d19fa1cc41848b250f3230dc06f400d80121e3c01a801d0ef60d8c278800b0fea003459885d7193e18b2006c03500121e3c00587f5183e114c236838709e600743bd8363100a02941c9850902e2162c07c81bd004e020c05d80b909b6005c64b86dd12ce1fac20984b88017001401a80090f1e0afc279801d0ef60d8c2788bef100a013c24c80510276175c05f80c509210016004878f003a1dec1b184f1006a2fbc08183930a121a3c65987f50faa002c3e483190076149402887f10bae17dc5a082190009002e01a80090f1e32cc3ea868f0fea00743bd836309e2177c0284009806a002c146800d0ec60024008877b09f2000416887f50fe215a460e87fb0be613a46478b7b0faa1cc41898125164a059c26c82190bf20012008c011002a1fea008c0130fea00343b180350012002c689801f0faa175c00887a900321eec13887990b2a027200cc009006a00343b18d1306621f52008c009006a00343b18d130faa004c3fa800b06b60044139826f0f321eec0c9808f04a6023200ac4f100261fd429b800a802705dc0068763006a002400585070ad21fec68c8b5d0faa1cc41c78313024a04dc592816700421362008c00d0ec600d4004800b051a00443bd800105a21fd43f885690bc21b4a008c009001a1d8c005803500221fc43098d930faa19fc689873d16ba1fea008c00d0ec600d4004800b00221fd43008ad903ea183c68987fa802300d400485690026324a004c00b031600d43f0835100221dec5f482ff19b203440a980090fea040c2fc864f0fe10046006876300160a34001400d80221fd4085800b001a1fec18180288023002c00882cd0fa9004601a80150fc2141c005800d0ff60d740a0828d060600440cf877b02de13e464e8c85005e006c00c80e3004a17e432784ab0986091c33a807f090e16d452484da804b002c00687fb0bbe0c0c01240198282006c01a85070fe230246c88a348023002c00687fb002a1f8401a801102820a34080816f09f23274642802f003600d428380190a39006e236847501fd006601a8507001619bc3988b7b09da1fac2128016802300d4283800b001a00443fd85df051a00d46498adc802b00d4283800d0ff6002c1bf81a507ce12f4019400f8a5a1fc2006c00b001e1f8400687f101a6178417e81a506fe0d446cf8ca1031a1af435f866303f217fc08386a30cb2006414f80e10a8a02c2006c035002a1fd4283800f0fc20694005846d0019005600787e1034a002c22d83c6801f003c3fa800b0282062c00d80150faa183c09c8204803703240668d1f0ef500561b580350c860c443cc800b001e1fd4181838d09ee34442cd801f0bae371c0cf877b190a25cc04382330f51003e01a86430a0e003c008c19f0021003e01a85070c86003c008c1550ef5003e00580350c86003c64987f0801f0c0c1ad80350a0e007c32184f71a22153c1b5828d08f2033c63385f50a5e040c1088473095d002e01a87c90016003c3f080110faa00543fd801f0bda1fc41f685690fe9005600887d500161f2401a83cf005600e43b14011801e1f840088799002a09cc3d440158f92002c00787e10d0a2cbc33c80150ff612cc65f877b11361fc200ac38f006a190c68986910dea006a008c7c90016003c3f086850cf20e3c1858281006a07a4008826f0f5200543fd8d130d2211a400dc3bd0ec5005600787e10f92004413787a903d2002c3428b2f06160a042598cbf0ef6266c3f8401183d2003c3f0838f0f920c2c140800b006a00443fd84b30ef605bc27c8b4b190a1d8c1848275137608f2008c1e9071e0a041b2862109ee190c68880110b9e09d2007c00b071a1f2401a800f0ef609641aa87d5002a1e64182853d02a6034435d85f90c02040c5948b250fea35bc32787f10a5a13ac3b18dd904020bbc00d807901521eea00ac0150f521f24007877b04b21f54140800b00561fec1aa830d12c201dc2f680c9195a2eac3f84015801e1dec12c87d50f92002c01680150f3100b6007877b04b21f541aa87c900160e3401a830500ca054c5b080d119e21af42fc81030fea19e432787f1017631f421a8762801f1f2401a8d250ec6003c01e87fb055a00b401a87c91a4a1d8c007800b079e1f541c68037020600c201ec03500161a243fa8507060e0e345ad85db006714d43f840318bae00d46928763060e0e6c35885f918b209e2016c0350f9234943b1800b079e1f5400ac26d0251003e01a87c91a4a1d8c00584f900621fec6e88621079e1f54140836f02de320c00782b5061a0a9c5a88128801f021c2cd87c9001600b4126826d0f5208d43dd400b8f92062c01a800b07360694019400b8f9200d43f0803d003e) (ReplayFast.packedGroup 4 0x1fec2fe87e1001a0044678400780061fec003837500121e3c01a8cf311362df468f85bf0ec61f240bf87d50ace1fd2005c03500121e3c00187fb0bfa1f84006801107020e8435d8b25199a1fd40058b7f0fa9004601a80090f1e000c3fd85fd0fc20d541a8877b11361f22006c0090f1e00d417b83070faa32cc3b14007806a00243c780030ff617f43f08007072e32cc02187630ef60034005c03500121e3c00187fb072e010c3bd8cb30ec617f43f081310c9e17e45bc8060800f1ea401a80090f1e000c3fd85fd0fc20d4c3ea80070ec60bd400587f50c06339c3a586c5073a0bcc00287ba80171f5401a80090f1e000c3fd85fd0fc2001c3b182f5069a1ea2003c0070faa1ea401a80090f1e000c3fd85fd0fc20d4c28485d901aa0bdc00940078faa1ea401a80090f1e000c3fd85fd0fc21fac008877b001606ac3b18015000a12943dd80070f9100563ea803500061fec3d480090f1e17f43f082f706a6004e67887f4802313dc1bb8cf31a922df44d98b4900be157a005c4ef0cf21af420a400580121e3c01a82cf02a21dec0d587628007002c01a801100261f242ef80050fc20bfc005862700121e3c3f885f309d20c8c58087370d4a1b9c0018763064236cc02b40038f921f84004878f006a32cc00187d501ae1dea009c00b000a))) (q (ReplayFast.packedGroup 3 0x1e3c3fa8d3d0faa00d400187fb07360dec003876300161dec3388b7d001e024c13b400f8fea00243c78d3d000e003c00187fb0faa0dec3b1800b0ef62df4004878f006a14240cb807b014a19c43dd800517ae02ec6d580b50b3a29a402387a9190e0522007c7f500121e3c69e8b930fa9001e004878f02a2001a005c005001d001e004878f1a7a1f541bd803500061fec27b8c1d1a72114c052860300061fec3dd800d0176167436e87a908061fac5af85d70d61001601a80030ff613dc31080090f1e14240b885fd0fc2002c003877b03561d8c00887f508da001408f8d3909b612b40418c68802300d4004878f0006) (q (ReplayFast.packedGroup 1 0x2c3bd83770b7e00043ea810d0ec5002e003803500121e3c00187fb0bfa1f841aa800d19e1001e01a80030ff600243c78509000e19943f040078012) (ReplayFast.packedGroup 0 0x6a00243c780030ff600143f8800708ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19673 : (runProg 6 (evenMask 217) (s19673,get4 s19673 0) p19673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h39 h44 h56 h60 h63 h64 h72 h80 h88 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have good : Claims4 f s19673 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4907,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1017,(R (R Z6506 u44 44) u108 108),Z1017,Z1017⟩,(R Z1870 u108 108),(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u65 Z232 65),Z5210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),Z6793,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2159 u44 44),Z3460⟩,⟨⟨Z510,Z5525,Z510,Z510⟩,⟨(R u60 Z1428 60),(R Z7731 u64 64),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2363 109),Z3760⟩,⟨⟨(R Z718 u80 80),Z6140,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u63 (R u29 Z1557 29) 63),Z2628,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4970,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z6576 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1948,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z297 u72 72),Z5259,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1336,(R Z7166 u64 64),Z1336,Z1336⟩,Z2229,Z3563⟩,⟨⟨Z546,Z5656,Z546,Z546⟩,(R Z1462 u124 124),(R (R Z2486 u80 80) u108 108),Z3854⟩,⟨⟨Z780,Z6220,Z780,Z780⟩,(R Z1629 u64 64),(R Z2755 u56 56),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5064,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1131,Z6624,Z1131,Z1131⟩,(R u39 Z1978 39),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R u65 Z440 65),Z5352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R (R (R Z7437 u44 44) u80 80) u108 108),Z1368,Z1368⟩,(R u109 Z2314 109),Z3617⟩,⟨⟨Z565,Z5992,Z565,Z565⟩,(R u93 Z1492 93),(R u49 Z2530 49),Z3881⟩,⟨⟨Z923,(R (R (R Z6324 u44 44) u80 80) u108 108),Z923,Z923⟩,Z1753,(R (R Z2835 u120 120) u127 127),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5131,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1179 88),(R Z6672 u64 64),(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3341⟩,⟨⟨Z491,Z5420,Z491,Z491⟩,⟨Z1409,(R (R Z7494 u44 44) u108 108),Z1409,Z1409⟩,(R u45 Z2331 45),Z3706⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z6076 u44 44) u108 108),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u29 Z1509 29),(R u49 Z2579 49),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨(R Z983 u81 81),Z6406,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1830,(R u60 Z2962 60),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4916,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z6524,Z1023,Z1023⟩,(R (R Z1920 u97 97) u103 103),Z3045⟩,⟨⟨Z255,(R (R Z5218 u56 56) u120 120),Z255,Z255⟩,⟨(R u93 Z1293 93),Z6807,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2179,Z3465⟩,⟨⟨Z518,Z5535,Z518,Z518⟩,⟨(R u60 Z1433 60),(R (R Z7820 u44 44) u108 108),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2412 109),Z3765⟩,⟨⟨Z722,Z6148,Z722,Z722⟩,(R u29 Z1567 29),(R (R Z2676 u120 120) u124 124),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5005,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z6586,Z1095,Z1095⟩,Z1960,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z317,Z5266,Z317,Z317⟩,⟨Z1347,(R (R Z7381 u44 44) u108 108),Z1347,Z1347⟩,Z2235,Z3572⟩,⟨⟨Z551,Z5736,Z551,Z551⟩,(R u29 Z1470 29),(R u113 Z2507 113),Z3861⟩,⟨⟨Z787,(R (R Z6266 u44 44) u108 108),Z787,Z787⟩,(R u88 Z1641 88),Z2777,(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5071,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1135 88),(R (R Z6636 u44 44) u108 108),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u39 Z1989 39),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z459,Z5375,Z459,Z459⟩,⟨Z1381,(R (R (R Z7461 u44 44) u80 80) u108 108),Z1381,Z1381⟩,(R u109 Z2318 109),Z3632⟩,⟨⟨Z570,(R (R Z6004 u44 44) u108 108),Z570,Z570⟩,(R u93 Z1496 93),(R u113 Z2550 113),Z3885⟩,⟨⟨(R Z932 u81 81),(R (R Z6346 u64 64) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1762 u97 97),(R (R Z2839 u103 103) u127 127),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z176,Z5141,Z176,Z176⟩,⟨Z1193,Z6694,Z1193,Z1193⟩,(R u45 Z2090 45),Z3359⟩,⟨⟨Z497,Z5443,Z497,Z497⟩,⟨Z1413,(R (R Z7532 u44 44) u108 108),Z1413,Z1413⟩,(R u45 Z2335 45),Z3713⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6092,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u93 Z1529 93),(R u49 Z2590 49),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z989,Z6416,Z989,Z989⟩,Z1848,Z2989,(R (R Z4871 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4928,Z35,Z35⟩,⟨Z1029,(R (R Z6542 u44 44) u108 108),Z1029,Z1029⟩,Z1930,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z270 u8 8),Z5226,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1321,Z6833,Z1321,Z1321⟩,(R Z2185 u108 108),Z3498⟩,⟨⟨Z531,Z5557,Z531,Z531⟩,⟨Z1444,(R (R (R Z7829 u44 44) u64 64) u108 108),Z1444,Z1444⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3793⟩,⟨⟨(R Z748 u47 47),Z6184,(R Z748 u47 47),(R Z748 u47 47)⟩,(R u93 Z1581 93),(R (R Z2680 u120 120) u124 124),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5022,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1116 u24 24),(R Z6600 u64 64),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1967,Z3195⟩,⟨⟨(R Z347 u72 72),(R (R Z5308 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,(R Z7398 u80 80),Z1353,Z1353⟩,(R Z2239 u108 108),Z3591⟩,⟨⟨Z557,(R (R Z5807 u56 56) u120 120),Z557,Z557⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2515 113),Z3873⟩,⟨⟨Z796,Z6278,Z796,Z796⟩,Z1723,(R Z2782 u120 120),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5096,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z6644 u44 44) u108 108),Z1148,Z1148⟩,(R (R u39 Z2002 39) u47 47),Z3323⟩,⟨⟨Z473,Z5384,Z473,Z473⟩,⟨Z1394,(R (R (R Z7468 u44 44) u80 80) u108 108),Z1394,Z1394⟩,(R u109 Z2322 109),Z3641⟩,⟨⟨Z579,(R Z6028 u64 64),Z579,Z579⟩,(R u29 Z1501 29),(R u113 Z2554 113),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨(R Z959 u17 17),Z6358,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1800,(R u113 Z2928 113),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5158,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1232 88),(R Z6712 u64 64),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u109 Z2116 109),Z3427⟩,⟨⟨Z501,Z5458,Z501,Z501⟩,⟨(R u60 Z1417 60),(R Z7566 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2339 45),Z3722⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6110 u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1533 93),(R u113 Z2604 113),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z997,(R (R Z6424 u44 44) u108 108),Z997,Z997⟩,Z1857,(R Z2994 u124 124),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4962 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1034 88),Z6556,(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1940,(R u60 Z3067 60)⟩,⟨⟨Z291,Z5247,Z291,Z291⟩,⟨Z1329,(R (R (R Z7075 u44 44) u80 80) u108 108),Z1329,Z1329⟩,Z2189,Z3530⟩,⟨⟨Z542,Z5633,Z542,Z542⟩,⟨Z1451,(R Z7847 u64 64),Z1451,Z1451⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3813⟩,⟨⟨(R Z773 u80 80),Z6204,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u93 Z1593 93),Z2731,(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5052 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),Z6612,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1973,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5325,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1357,(R Z7412 u80 80),Z1357,Z1357⟩,(R u45 Z2299 45),Z3613⟩,⟨⟨Z561,Z5960,Z561,Z561⟩,(R u93 Z1488 93),(R u49 Z2526 49),Z3877⟩,⟨⟨Z901,(R Z6306 u80 80),Z901,Z901⟩,(R Z1733 u33 33),Z2787,(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),Z6658,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2041,Z3333⟩,⟨⟨Z483,(R (R Z5399 u56 56) u120 120),Z483,Z483⟩,⟨Z1403,(R (R (R Z7472 u44 44) u80 80) u108 108),Z1403,Z1403⟩,(R u109 Z2326 109),Z3675⟩,⟨⟨Z593,Z6064,Z593,Z593⟩,(R u29 Z1505 29),(R u113 Z2558 113),(R (R Z4739 u8 8) u72 72)⟩,⟨⟨Z970,(R (R Z6374 u44 44) u108 108),Z970,Z970⟩,Z1818,(R u60 Z2947 60),(R (R Z4849 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R Z6782 u80 80),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,Z2136,Z3452⟩,⟨⟨Z505,Z5492,Z505,Z505⟩,⟨(R u60 Z1422 60),(R (R Z7712 u44 44) u108 108),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2359 109),Z3738⟩,⟨⟨Z694,Z6132,Z694,Z694⟩,Z1553,(R u113 Z2614 113),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨Z1004,Z6440,Z1004,Z1004⟩,(R Z1866 u108 108),Z2999,(R (R Z4896 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4908,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1020 88),(R (R Z6508 u44 44) u108 108),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u45 (R u39 Z1873 39) 45),(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u65 Z233 65),Z5211,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),Z6795,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2160 u44 44),Z3462⟩,⟨⟨Z512,Z5526,Z512,Z512⟩,⟨(R u60 Z1429 60),(R (R Z7778 u44 44) u108 108),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2364 109),Z3762⟩,⟨⟨(R Z719 u80 80),(R (R Z6142 u44 44) u108 108),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u29 Z1564 29),(R u60 Z2648 60),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4972,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),Z6578,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1951,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z299 u72 72),Z5261,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1341,(R (R (R Z7195 u44 44) u80 80) u108 108),Z1341,Z1341⟩,Z2230,Z3564⟩,⟨⟨Z547,Z5661,Z547,Z547⟩,(R Z1464 u124 124),(R (R Z2487 u80 80) u108 108),Z3858⟩,⟨⟨Z781,Z6224,Z781,Z781⟩,(R (R Z1630 u24 24) u64 64),(R Z2757 u56 56),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5066,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1132 88),(R (R Z6630 u44 44) u108 108),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u39 Z1983 39),Z3306⟩,⟨⟨(R u65 Z446 65),Z5354,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z7438 u80 80),Z1369,Z1369⟩,(R u109 Z2315 109),Z3618⟩,⟨⟨Z566,Z5996,Z566,Z566⟩,(R u93 Z1493 93),(R u49 Z2531 49),Z3882⟩,⟨⟨Z926,(R Z6326 u80 80),Z926,Z926⟩,Z1756,(R (R Z2836 u103 103) u120 120),(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5136,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1180 88),Z6676,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3351⟩,⟨⟨Z492,Z5429,Z492,Z492⟩,⟨Z1410,Z7495,Z1410,Z1410⟩,(R u45 Z2332 45),Z3707⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6080,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u29 Z1510 29),(R u49 Z2586 49),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z984 u81 81),Z6408,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1834,Z2965,(R (R Z4857 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4923,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1026 88),(R Z6532 u64 64),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1924,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z256,Z5220,Z256,Z256⟩,⟨(R Z1304 u81 81),(R (R Z6811 u44 44) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2182,Z3488⟩,⟨⟨Z519,(R (R Z5538 u56 56) u120 120),Z519,Z519⟩,⟨Z1440,(R (R Z7821 u44 44) u108 108),Z1440,Z1440⟩,(R u109 Z2421 109),Z3767⟩,⟨⟨Z724,Z6152,Z724,Z724⟩,(R u63 (R u29 Z1568 29) 63),(R Z2677 u120 120),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5006,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z6588,Z1102,Z1102⟩,Z1962,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u39 Z320 39),(R (R Z5294 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1348,(R Z7391 u64 64),Z1348,Z1348⟩,(R Z2236 u108 108),Z3575⟩,⟨⟨Z554,(R (R Z5757 u56 56) u120 120),Z554,Z554⟩,(R u29 Z1471 29),(R u113 Z2508 113),Z3864⟩,⟨⟨Z789,(R (R Z6268 u44 44) u108 108),Z789,Z789⟩,(R u88 Z1647 88),Z2778,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5090,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1137 88),(R (R Z6638 u44 44) u108 108),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u39 Z1996 39),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z466,(R (R Z5378 u56 56) u120 120),Z466,Z466⟩,⟨Z1382,(R Z7462 u80 80),Z1382,Z1382⟩,(R u109 Z2319 109),Z3633⟩,⟨⟨Z571,Z6008,Z571,Z571⟩,(R u93 Z1497 93),(R u113 Z2551 113),Z3886⟩,⟨⟨(R Z933 u81 81),(R (R Z6348 u64 64) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1763 u97 97),(R u49 Z2895 49),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5142,Z182,Z182⟩,⟨Z1200,(R Z6700 u64 64),Z1200,Z1200⟩,(R Z2107 u33 33),Z3375⟩,⟨⟨Z498,(R (R Z5450 u56 56) u120 120),Z498,Z498⟩,⟨Z1414,(R (R Z7539 u44 44) u108 108),Z1414,Z1414⟩,(R u45 Z2336 45),Z3716⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6096,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1530 93),(R u49 Z2591 49),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨Z991,Z6418,Z991,Z991⟩,Z1851,Z2990,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4932,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1030,(R (R Z6544 u44 44) u108 108),Z1030,Z1030⟩,Z1934,(R u60 Z3054 60)⟩,⟨⟨Z281,Z5228,Z281,Z281⟩,⟨Z1322,Z6835,Z1322,Z1322⟩,(R Z2186 u108 108),Z3500⟩,⟨⟨Z536,Z5588,Z536,Z536⟩,⟨Z1445,(R (R Z7830 u44 44) u108 108),Z1445,Z1445⟩,(R (R Z2457 u44 44) u47 47),Z3794⟩,⟨⟨(R Z750 u47 47),Z6192,(R Z750 u47 47),(R Z750 u47 47)⟩,(R u93 Z1582 93),(R u49 Z2682 49),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5025 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1118 u24 24),(R (R Z6604 u44 44) u108 108),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1969,Z3207⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5314,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1354,(R Z7400 u80 80),Z1354,Z1354⟩,(R Z2240 u108 108),Z3593⟩,⟨⟨Z558,Z5845,Z558,Z558⟩,(R u93 Z1484 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3874⟩,⟨⟨Z883,(R Z6290 u64 64),Z883,Z883⟩,Z1729,(R Z2783 u120 120),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5097,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,(R (R Z6648 u44 44) u108 108),Z1164,Z1164⟩,Z2030,Z3325⟩,⟨⟨Z475,(R (R Z5386 u56 56) u120 120),Z475,Z475⟩,⟨Z1395,(R (R (R Z7469 u44 44) u80 80) u108 108),Z1395,Z1395⟩,(R u109 Z2323 109),Z3642⟩,⟨⟨Z582,Z6036,Z582,Z582⟩,(R u29 Z1502 29),(R u113 Z2555 113),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R Z960 u17 17),Z6360,(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R Z1814 u97 97) u103 103),(R u113 Z2933 113),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5172,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1238 88),Z6775,(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u109 Z2121 109),Z3434⟩,⟨⟨Z502,Z5459,Z502,Z502⟩,⟨Z1418,(R (R Z7581 u44 44) u108 108),Z1418,Z1418⟩,(R u109 Z2356 109),Z3733⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6114,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1534 93),(R u113 Z2605 113),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z998,Z6426,Z998,Z998⟩,Z1860,(R Z2995 u124 124),(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4966,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1039,Z6560,Z1039,Z1039⟩,Z1943,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z293,Z5252,Z293,Z293⟩,⟨Z1330,(R (R Z7088 u44 44) u108 108),Z1330,Z1330⟩,Z2209,Z3531⟩,⟨⟨Z543,Z5636,Z543,Z543⟩,⟨Z1453,(R Z7852 u64 64),Z1453,Z1453⟩,Z2469,Z3816⟩,⟨⟨(R Z774 u80 80),(R (R Z6206 u44 44) u108 108),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1606,Z2734,(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5058,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1122 88),Z6614,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1974,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z352 u103 103),Z5340,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,(R (R (R Z7416 u44 44) u80 80) u108 108),Z1358,Z1358⟩,(R u45 Z2306 45),Z3614⟩,⟨⟨Z562,Z5964,Z562,Z562⟩,(R u93 Z1489 93),(R u49 Z2527 49),Z3878⟩,⟨⟨(R Z906 u17 17),(R Z6308 u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,(R Z1735 u33 33),(R u63 (R u39 Z2801 39) 63),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z139,Z5108,Z139,Z139⟩,⟨(R u88 Z1175 88),Z6660,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2067,Z3335⟩,⟨⟨Z486,Z5401,Z486,Z486⟩,⟨Z1406,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z1406,Z1406⟩,(R u109 Z2328 109),Z3677⟩,⟨⟨Z599,Z6068,Z599,Z599⟩,(R u29 Z1506 29),Z2575,(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z979,(R (R Z6376 u44 44) u108 108),Z979,Z979⟩,Z1821,(R u60 Z2949 60),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5197,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R Z6785 u80 80),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,Z2156,Z3454⟩,⟨⟨Z506,(R (R Z5499 u56 56) u120 120),Z506,Z506⟩,⟨(R u60 Z1423 60),(R (R Z7715 u44 44) u108 108),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2360 109),Z3756⟩,⟨⟨Z695,Z6134,Z695,Z695⟩,(R u29 Z1554 29),(R u113 Z2615 113),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1005,Z6496,Z1005,Z1005⟩,Z1867,(R u63 (R u60 Z3000 60) 63),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4910,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1021 88),Z6512,(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u109 Z1905 109),(R u60 Z3009 60)⟩,⟨⟨Z244,Z5215,Z244,Z244⟩,⟨(R u93 Z1287 93),(R (R Z6799 u44 44) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2162 u44 44),Z3463⟩,⟨⟨Z513,(R (R Z5528 u56 56) u120 120),Z513,Z513⟩,⟨(R u60 Z1431 60),(R (R Z7801 u44 44) u108 108),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2365 109),Z3763⟩,⟨⟨(R Z720 u80 80),(R (R Z6144 u44 44) u108 108),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u29 Z1565 29),(R Z2651 u56 56),(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4977,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z6580,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1954,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,Z5263,Z300,Z300⟩,⟨Z1343,Z7349,Z1343,Z1343⟩,Z2232,Z3566⟩,⟨⟨Z548,Z5723,Z548,Z548⟩,(R u29 Z1468 29),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3859⟩,⟨⟨Z783,Z6242,Z783,Z783⟩,(R (R Z1631 u24 24) u64 64),Z2768,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5068,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1133 88),(R (R Z6632 u44 44) u108 108),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u39 Z1984 39),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5359 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z7443 u64 64) u80 80),Z1370,Z1370⟩,(R u109 Z2316 109),Z3619⟩,⟨⟨Z567,Z6000,Z567,Z567⟩,(R u93 Z1494 93),(R u49 Z2532 49),Z3883⟩,⟨⟨(R Z930 u81 81),(R Z6328 u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1759 u97 97),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z5138,Z165,Z165⟩,⟨(R u88 Z1181 88),Z6680,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2083,Z3352⟩,⟨⟨Z495,Z5432,Z495,Z495⟩,⟨Z1411,(R (R Z7515 u44 44) u108 108),Z1411,Z1411⟩,(R u45 Z2333 45),Z3708⟩,⟨⟨(R Z615 u108 108),Z6084,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u93 Z1527 93),(R u49 Z2587 49),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R Z985 u81 81),Z6412,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1837,Z2978,(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4924,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1027 88),Z6536,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1925,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z264,Z5223,Z264,Z264⟩,⟨Z1307,Z6812,Z1307,Z1307⟩,(R Z2183 u108 108),Z3489⟩,⟨⟨Z522,Z5540,Z522,Z522⟩,⟨Z1441,(R (R Z7825 u44 44) u108 108),Z1441,Z1441⟩,(R (R Z2433 u103 103) u127 127),Z3771⟩,⟨⟨Z729,Z6154,Z729,Z729⟩,(R u63 (R u29 Z1569 29) 63),(R Z2678 u124 124),(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5007,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,Z6592,Z1105,Z1105⟩,Z1963,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z340,Z5296,Z340,Z340⟩,⟨Z1349,(R Z7396 u64 64),Z1349,Z1349⟩,(R Z2237 u108 108),Z3579⟩,⟨⟨Z555,(R (R Z5798 u56 56) u120 120),Z555,Z555⟩,(R u29 Z1475 29),(R u113 Z2511 113),Z3866⟩,⟨⟨Z790,Z6270,Z790,Z790⟩,(R u88 Z1650 88),Z2780,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5091,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z6640 u44 44) u108 108),Z1140,Z1140⟩,(R (R u39 Z1999 39) u47 47),Z3317⟩,⟨⟨Z471,Z5380,Z471,Z471⟩,⟨Z1383,(R Z7465 u80 80),Z1383,Z1383⟩,(R u109 Z2320 109),Z3635⟩,⟨⟨Z573,Z6016,Z573,Z573⟩,(R u93 Z1498 93),(R u113 Z2552 113),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨(R Z934 u81 81),Z6350,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1765,(R u113 Z2921 113),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5143,Z187,Z187⟩,⟨(R u88 Z1228 88),Z6701,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u109 Z2110 109),Z3412⟩,⟨⟨Z499,Z5452,Z499,Z499⟩,⟨Z1415,(R (R Z7548 u44 44) u108 108),Z1415,Z1415⟩,(R u45 Z2337 45),Z3718⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6100 u64 64),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1531 93),(R u113 Z2602 113),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z992,Z6420,Z992,Z992⟩,Z1854,Z2991,(R (R Z4874 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4952,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,Z6548,Z1031,Z1031⟩,Z1936,(R u60 Z3056 60)⟩,⟨⟨Z282,(R (R Z5231 u56 56) u120 120),Z282,Z282⟩,⟨Z1323,(R (R Z7009 u44 44) u108 108),Z1323,Z1323⟩,Z2187,Z3505⟩,⟨⟨Z539,Z5601,Z539,Z539⟩,⟨Z1447,(R (R (R Z7831 u44 44) u64 64) u108 108),Z1447,Z1447⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3799⟩,⟨⟨(R Z771 u80 80),Z6196,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u93 Z1590 93),(R u113 Z2713 113),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5027,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),Z6606,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1971,Z3208⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5317,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1355,(R (R (R Z7404 u44 44) u80 80) u108 108),Z1355,Z1355⟩,Z2241,Z3594⟩,⟨⟨Z559,(R (R Z5864 u56 56) u120 120),Z559,Z559⟩,(R u93 Z1485 93),(R u49 Z2523 49),Z3875⟩,⟨⟨Z894,(R Z6294 u80 80),Z894,Z894⟩,Z1730,(R Z2784 u120 120),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5100,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1167,Z1167⟩,(R u39 Z2032 39),Z3327⟩,⟨⟨Z476,Z5388,Z476,Z476⟩,⟨Z1396,(R (R (R Z7470 u44 44) u80 80) u108 108),Z1396,Z1396⟩,(R u109 Z2324 109),Z3649⟩,⟨⟨(R Z588 u44 44),Z6052,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u29 Z1503 29),(R u113 Z2556 113),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R Z962 u17 17),Z6366,(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1815 u97 97),(R u113 Z2934 113),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5176,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z6779 u80 80),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,(R u109 Z2122 109),Z3437⟩,⟨⟨Z503,Z5474,Z503,Z503⟩,⟨Z1419,Z7582,Z1419,Z1419⟩,(R u109 Z2357 109),Z3735⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6118,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1535 93),(R u113 Z2612 113),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z999,Z6428,Z999,Z999⟩,Z1863,(R Z2996 u124 124),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4967,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z6564,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1945,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z294 u72 72),(R (R Z5254 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1332,(R (R Z7138 u44 44) u108 108),Z1332,Z1332⟩,(R (R Z2210 u44 44) u47 47),Z3536⟩,⟨⟨Z544,Z5645,Z544,Z544⟩,Z1456,(R (R Z2483 u80 80) u108 108),Z3823⟩,⟨⟨Z776,(R (R Z6208 u44 44) u108 108),Z776,Z776⟩,(R Z1627 u24 24),Z2743,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5059,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1124 88),Z6616,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1975,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z408 1),Z5342,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R Z7417 u80 80),Z1359,Z1359⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3615⟩,⟨⟨Z563,Z5980,Z563,Z563⟩,(R u93 Z1490 93),(R u49 Z2528 49),Z3879⟩,⟨⟨(R Z907 u17 17),(R Z6316 u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,(R Z1736 u33 33),(R u63 (R u39 Z2807 39) 63),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5111 u56 56) u120 120),Z141,Z141⟩,⟨(R u88 Z1177 88),Z6664,(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R (R Z2077 u103 103) u120 120),Z3337⟩,⟨⟨Z488,(R (R Z5404 u56 56) u120 120),Z488,Z488⟩,⟨Z1407,(R (R Z7487 u64 64) u80 80),Z1407,Z1407⟩,Z2329,Z3684⟩,⟨⟨Z605,Z6072,Z605,Z605⟩,(R u29 Z1507 29),(R u49 Z2576 49),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨Z980,Z6378,Z980,Z980⟩,Z1822,(R u60 Z2958 60),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5204 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R (R (R Z6786 u44 44) u80 80) u108 108),Z1254,Z1254⟩,(R Z2157 u44 44),Z3456⟩,⟨⟨Z507,Z5510,Z507,Z507⟩,⟨Z1425,(R (R Z7716 u44 44) u108 108),Z1425,Z1425⟩,(R u109 Z2361 109),Z3758⟩,⟨⟨Z696,Z6136,Z696,Z696⟩,(R u29 Z1555 29),(R u113 Z2616 113),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1009,Z6500,Z1009,Z1009⟩,(R Z1868 u108 108),(R u60 Z3002 60),Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4912,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1022 88),Z6516,(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u109 Z1906 109),(R u63 Z3018 63)⟩,⟨⟨Z247,Z5217,Z247,Z247⟩,⟨(R u93 Z1292 93),Z6800,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2170,Z3464⟩,⟨⟨Z517,Z5533,Z517,Z517⟩,⟨(R u60 Z1432 60),(R Z7811 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2409 109),Z3764⟩,⟨⟨(R Z721 u80 80),Z6146,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u63 (R u29 Z1566 29) 63),(R (R Z2675 u120 120) u124 124),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5003,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1091 u81 81),Z6584,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1956,Z3158⟩,⟨⟨(R u39 Z315 39),(R (R Z5264 u56 56) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1345,Z7351,Z1345,Z1345⟩,Z2233,Z3570⟩,⟨⟨Z550,(R (R Z5734 u56 56) u120 120),Z550,Z550⟩,(R u29 Z1469 29),(R u113 Z2506 113),Z3860⟩,⟨⟨Z784,Z6258,Z784,Z784⟩,(R (R Z1632 u24 24) u64 64),Z2769,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5069 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),(R (R Z6634 u44 44) u108 108),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u39 Z1987 39),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z455,Z5373,Z455,Z455⟩,⟨Z1380,(R (R (R Z7454 u44 44) u80 80) u108 108),Z1380,Z1380⟩,(R u109 Z2317 109),Z3620⟩,⟨⟨Z568,(R (R Z6002 u44 44) u108 108),Z568,Z568⟩,(R u93 Z1495 93),(R u113 Z2549 113),Z3884⟩,⟨⟨(R Z931 u81 81),(R Z6334 u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,(R Z1761 u97 97),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5139,Z175,Z175⟩,⟨(R u88 Z1184 88),Z6692,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u45 Z2084 45),Z3357⟩,⟨⟨Z496,Z5441,Z496,Z496⟩,⟨Z1412,Z7516,Z1412,Z1412⟩,(R u45 Z2334 45),Z3710⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6088,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u93 Z1528 93),(R u49 Z2588 49),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R Z986 u81 81),Z6414,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1845,Z2979,(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4926,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 Z1028 88),Z6540,(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1927,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z267,Z5224,Z267,Z267⟩,⟨Z1317,(R (R Z6832 u44 44) u108 108),Z1317,Z1317⟩,(R Z2184 u108 108),Z3495⟩,⟨⟨Z524,(R (R Z5547 u56 56) u120 120),Z524,Z524⟩,⟨Z1442,(R (R Z7828 u44 44) u108 108),Z1442,Z1442⟩,Z2435,Z3773⟩,⟨⟨(R Z747 u47 47),Z6156,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u93 Z1580 93),(R (R Z2679 u120 120) u124 124),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5010,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6596,Z1114,Z1114⟩,Z1966,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z343,(R (R Z5303 u56 56) u120 120),Z343,Z343⟩,⟨Z1350,(R Z7397 u64 64),Z1350,Z1350⟩,(R Z2238 u108 108),Z3589⟩,⟨⟨Z556,Z5800,Z556,Z556⟩,(R u29 Z1477 29),(R u113 Z2512 113),Z3868⟩,⟨⟨Z793,Z6272,Z793,Z793⟩,(R Z1655 u80 80),(R Z2781 u120 120),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5095,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,(R (R Z6642 u44 44) u108 108),Z1146,Z1146⟩,(R (R u39 Z2001 39) u47 47),Z3318⟩,⟨⟨Z472,Z5383,Z472,Z472⟩,⟨Z1388,(R (R Z7467 u64 64) u80 80),Z1388,Z1388⟩,(R u109 Z2321 109),Z3639⟩,⟨⟨Z577,Z6020,Z577,Z577⟩,(R u93 Z1499 93),(R u113 Z2553 113),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z941,Z6352,Z941,Z941⟩,(R Z1789 u33 33),(R u113 Z2927 113),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5146,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1229 88),Z6704,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u109 Z2115 109),Z3417⟩,⟨⟨Z500,Z5457,Z500,Z500⟩,⟨Z1416,Z7558,Z1416,Z1416⟩,(R u45 Z2338 45),Z3719⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6106,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1532 93),(R u113 Z2603 113),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z993,(R (R Z6422 u44 44) u108 108),Z993,Z993⟩,Z1856,(R Z2993 u124 124),(R (R Z4884 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4955,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1032 88),Z6552,(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1937,(R u60 Z3061 60)⟩,⟨⟨Z290,Z5233,Z290,Z290⟩,⟨Z1328,(R Z7053 u80 80),Z1328,Z1328⟩,(R Z2188 u108 108),Z3528⟩,⟨⟨Z541,Z5606,Z541,Z541⟩,⟨Z1450,(R (R (R Z7832 u44 44) u64 64) u108 108),Z1450,Z1450⟩,(R (R Z2459 u47 47) u64 64),Z3800⟩,⟨⟨(R Z772 u80 80),Z6200,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u93 Z1591 93),(R u113 Z2714 113),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5047 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1120,Z6608,Z1120,Z1120⟩,Z1972,Z3209⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5320,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1356,(R Z7405 u80 80),Z1356,Z1356⟩,(R u45 Z2298 45),Z3596⟩,⟨⟨Z560,Z5956,Z560,Z560⟩,(R u93 Z1486 93),(R u49 Z2525 49),Z3876⟩,⟨⟨Z900,(R Z6298 u80 80),Z900,Z900⟩,Z1731,(R Z2786 u120 120),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5103,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1169 u24 24),Z6656,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u39 Z2035 39),Z3331⟩,⟨⟨Z478,Z5398,Z478,Z478⟩,⟨Z1400,(R (R (R Z7471 u44 44) u80 80) u108 108),Z1400,Z1400⟩,(R u109 Z2325 109),Z3672⟩,⟨⟨(R Z591 u44 44),Z6060,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u29 Z1504 29),(R u113 Z2557 113),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z967,Z6368,Z967,Z967⟩,(R (R Z1817 u97 97) u103 103),Z2946,(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z5188 u56 56) u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z6780 u80 80),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,(R Z2133 u97 97),Z3451⟩,⟨⟨Z504,(R (R Z5490 u56 56) u120 120),Z504,Z504⟩,⟨(R u60 Z1420 60),(R Z7631 u64 64),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2358 109),Z3737⟩,⟨⟨Z671,Z6120,Z671,Z671⟩,(R u93 Z1536 93),(R u113 Z2613 113),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1003,Z6434,Z1003,Z1003⟩,(R Z1865 u108 108),(R Z2998 u124 124),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4968,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z6574 u44 44) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1946,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R Z296 u72 72),Z5256,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1333,(R (R Z7154 u44 44) u108 108),Z1333,Z1333⟩,(R (R Z2212 u44 44) u47 47),Z3540⟩,⟨⟨Z545,Z5654,Z545,Z545⟩,(R Z1461 u124 124),(R (R Z2484 u80 80) u108 108),Z3830⟩,⟨⟨Z778,Z6216,Z778,Z778⟩,(R (R Z1628 u24 24) u64 64),Z2754,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5062,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1125 88),Z6620,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1976,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z434 65),Z5343,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R Z7436 u80 80),Z1360,Z1360⟩,(R u109 Z2313 109),Z3616⟩,⟨⟨Z564,Z5988,Z564,Z564⟩,(R u93 Z1491 93),(R u49 Z2529 49),Z3880⟩,⟨⟨Z920,(R (R (R Z6322 u44 44) u80 80) u108 108),Z920,Z920⟩,Z1749,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5127,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1178 88),Z6668,(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3339⟩,⟨⟨Z489,Z5419,Z489,Z489⟩,⟨Z1408,Z7490,Z1408,Z1408⟩,(R u45 Z2330 45),Z3703⟩,⟨⟨(R Z612 u80 80),(R (R Z6074 u44 44) u108 108),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u29 Z1508 29),(R u49 Z2578 49),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z981,Z6386,Z981,Z981⟩,Z1828,(R u60 Z2959 60),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5208,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R Z6787 u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2158 u44 44),Z3458⟩,⟨⟨Z509,Z5521,Z509,Z509⟩,⟨(R u60 Z1426 60),Z7724,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2362 109),Z3759⟩,⟨⟨Z714,Z6138,Z714,Z714⟩,(R u29 Z1556 29),(R u113 Z2617 113),(R (R Z4768 u8 8) u72 72)⟩,⟨⟨(R u88 Z1016 88),Z6504,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R Z1869 u108 108),(R u63 (R u60 Z3004 60) 63),Z4906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19673 ok19673)
