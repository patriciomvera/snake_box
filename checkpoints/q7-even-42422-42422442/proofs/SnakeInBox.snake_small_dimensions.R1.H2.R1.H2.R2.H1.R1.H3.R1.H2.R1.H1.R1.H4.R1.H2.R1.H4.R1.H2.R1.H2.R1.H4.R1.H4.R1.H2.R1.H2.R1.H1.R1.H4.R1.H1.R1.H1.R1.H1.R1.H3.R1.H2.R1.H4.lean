import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25299 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963877533110681628) (lf 155653) (lf 155653)) (node (lf 999886538786652302) (lf 1008911876090232878) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 9445804899425009385484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527)) (node (node (lf 110511187370117) (lf 5756068777307456864272) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 747682759421771784) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 891795194289520662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17249001705)) (node (node (lf 10035389090457605750796) (lf 6715389545532692463640) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 1044925283906158628) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 129757942218856) (lf 135804116066455) (lf 135804116066455)) (lf 3309861)) (node (node (lf 87421443301523) (lf 1008893184392413214) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 140746616209416) (lf 1466539) (lf 1466539)) (node (lf 8657838175) (lf 8707908134668730171440) (lf 8657838175) (lf 8657838175)) (lf 3375457))) (node (node (node (lf 1335443) (lf 963864884029186092) (lf 1335443) (lf 1335443)) (node (lf 99517413499013) (lf 105565196386356) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575395639430) (lf 135249460641806) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613)) (node (node (lf 42333143932939) (lf 7822122127965194256400) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488486564) (lf 747682759690207244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 140748495257636) (lf 6510223433) (lf 6510223433)) (lf 140753999085758)) (node (node (lf 936845489248256136) (lf 864774696439644184) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1098981675319459988) (lf 1071953478740197424) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1549291054145634376) (lf 9445480653445977653284) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3359031)) (node (node (lf 6715326495144419672198) (lf 954849988058906654) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559213) (lf 7231916385199915925512) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 1153049056546455608) (lf 942147) (lf 942147)) (lf 3178869))) (node (node (node (lf 11074183301) (lf 900819985864613942) (lf 11074183301) (lf 11074183301)) (node (lf 3288653861) (lf 1008906378532192310) (lf 3288653861) (lf 3288653861)) (node (lf 57729259970569) (lf 9445795893325266255886) (lf 57729259970569) (lf 57729259970569)) (lf 16577880243)) (node (node (lf 702640716170477700) (lf 1008885487811018768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122137102) (lf 882790748645785614) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916691) (lf 127555160834096) (lf 14295916691) (lf 14295916691)) (lf 3293443)) (node (node (lf 46732801155093) (lf 774704902915325980) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1044949473161969744) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 792724797640802342) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 10330428896601853558792) (lf 98967589650476) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819292319) (lf 8560172030501967134728) (lf 12819292319) (lf 12819292319)) (lf 1876069) (lf 3506557))) (node (node (node (lf 11208351879) (lf 117653516156995) (lf 11208351879) (lf 11208351879)) (node (lf 3825606665) (lf 13422395464) (lf 3825606665) (lf 3825606665)) (node (lf 8560226109437932765320) (lf 7305658332095684329492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1684411689229533238)) (node (node (lf 711647915559436422) (lf 9664299024) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105564995944592) (lf 11812429872) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098999269653364932) (lf 129755526299716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277077)) (node (node (lf 99516339626117) (lf 7822284264148849655836) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543129) (lf 6493929528659879837704) (lf 4362543129) (lf 4362543129)) (node (lf 123160135106716) (lf 9003074048749571244070) (lf 123160135106716) (lf 123160135106716)) (lf 3457359)) (node (node (lf 10478164998020038606860) (lf 11543347244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151792) (lf 108861046964236) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443547845) (lf 864780748853870616)))) (node (node (node (node (lf 1106053) (lf 13087506460) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 116553870311470) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 675618013189423118) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577781927)) (node (node (lf 900799099506311300) (lf 6641512492847125954576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421184014633310388236) (lf 891797947497889800) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449747527) (lf 1107967979624529942) (lf 7449747527) (lf 7449747527)) (lf 16510779624)) (node (node (lf 114908697059469) (lf 83567984361496) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337380) (lf 91269867438118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 140753058660456) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3391789)) (node (node (lf 100615985504407) (lf 8264952079822667284510) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 8560027915313891016712) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 1044942872669356088) (lf 141302345474257) (lf 141302345474257)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 13087637548) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 7896161325630509187124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 6494001589552452780046) (lf 57729259987013) (lf 57729259987013)) (lf 13429720636300764741676)) (node (node (lf 24740957888517) (lf 7379409277394614468624) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488437388) (lf 891797947766325260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395921) (lf 108862791794726) (lf 53331750395921) (lf 53331750395921)) (lf 2105473)) (node (node (lf 10134659219) (lf 7822320290746845429784) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 127553751547960) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 1044925280483213348) (lf 778333) (lf 778333)) (lf 3359035)) (node (node (lf 7896026205551489900678) (lf 8265105202209998159902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12684992669) (lf 8707655911099364409352) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 7674737355146901635140) (lf 1876163) (lf 1876163)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 12215148598) (lf 1543577607) (lf 1543577607)) (node (lf 3825606695) (lf 117659958689846) (lf 3825606695) (lf 3825606695)) (node (lf 114912455614661) (lf 90169885884436) (lf 114912455614661) (lf 114912455614661)) (lf 7852433461)) (node (node (lf 774704907479523460) (lf 98965710602256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416622125) (lf 1071941932995690510) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 140749300564016) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 83418980840614172431630340) (lf 810733698323693596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974220161174) (lf 1071986464089030764) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 9445525690541763067942) (lf 6510321741) (lf 6510321741)) (lf 3293509)) (node (node (lf 10268885140) (lf 7896026213243641315372) (lf 10268885140) (lf 10268885140)) (node (lf 70922862534705) (lf 9445624753240890982408) (lf 70922862534705) (lf 70922862534705)) (lf 7852630117) (lf 107212048007184))) (node (node (node (lf 13356032135) (lf 1597516) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 14227767372) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 882786895388934164) (lf 630859) (lf 630859)) (lf 16577880279)) (node (node (lf 86871016292486) (lf 6346382606463792283672) (lf 86871016292486) (lf 86871016292486)) (node (lf 3691405331) (lf 13288824902) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269653250196) (lf 140750642741316) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3391773)) (node (node (lf 6641530511650192507012) (lf 109961632350236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516147) (lf 9445408580458776805384) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 936845484885475376) (lf 6510338079) (lf 6510338079)) (lf 3178841)) (node (node (lf 990878240020267148) (lf 117659287601196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 130851279847436) (lf 581699) (lf 581699)) (lf 7449944167) (lf 963853888912908312)))) (node (node (node (node (lf 1597573) (lf 963857187447791646) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 1008922871206674478) (lf 1351843) (lf 1351843)) (node (lf 5839069255) (lf 96766553096206) (lf 5839069255) (lf 5839069255)) (lf 1621353597059760200)) (node (node (lf 1006739467) (lf 7895891089861657165840) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 1071941932593037320) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920488879407054918) (lf 11006312484) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 7852630109)) (node (node (lf 97316510998665) (lf 7822230218754297856024) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702322573461) (lf 1071947981182058534) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167513) (lf 135255903092846) (lf 5839167513) (lf 5839167513)) (lf 3408175)) (node (node (lf 118209782161559) (lf 100066161770526) (lf 118209782161559) (lf 118209782161559)) (node (lf 532541) (lf 6494001586253917896712) (lf 532541) (lf 532541)) (node (lf 1153045214564942032) (lf 1044943972181000248) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178857))) (node (node (node (lf 4630814725) (lf 548910) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 123157382692916) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047028807) (lf 9445480641351349747726) (lf 7047028807) (lf 7047028807)) (lf 15906717868)) (node (node (lf 86321394720907) (lf 774698303832293392) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060967) (lf 1071941932861472780) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329702032) (lf 130853024677926) (lf 123159329702032) (lf 123159329702032)) (lf 17248821441)) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 891820488761327684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 8707745998485074772004) (lf 1810643) (lf 1810643)) (lf 3506491)) (node (node (lf 31337759301653) (lf 864785690750468140) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 891787497708126216) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 8707800059272789360708) (lf 1892547) (lf 1892547)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 963875879145463872) (lf 2617434119) (lf 2617434119)) (node (lf 7046897703) (lf 109964048269376) (lf 7046897703) (lf 7046897703)) (node (lf 114912455614601) (lf 108861583835156) (lf 114912455614601) (lf 114912455614601)) (lf 16443547861)) (node (node (lf 3154255887) (lf 7379562399781945344016) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622097) (lf 891797948303196180) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704818709) (lf 15570108472) (lf 5704818709) (lf 5704818709)) (lf 3195149)) (node (node (lf 99516339626131) (lf 7379508363183486566428) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 6051171642093026263048) (lf 3825655861) (lf 3825655861)) (node (lf 761941) (lf 1044926379994841126) (lf 761941) (lf 761941)) (lf 3260743)) (node (node (lf 237595) (lf 8265006130714777223212) (lf 237595) (lf 237595)) (node (lf 11806492703664705601584) (lf 78074720927756) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 6778560549) (lf 10939924496))) (node (node (node (lf 4899086345) (lf 14228676692) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 123159530176596) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710789) (lf 10066788374) (lf 59928551710789) (lf 59928551710789)) (lf 2023607)) (node (node (lf 44531361898509) (lf 702645109854011416) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 15973179502) (lf 12282388627) (lf 12282388627)) (node (lf 6376054855) (lf 134153707094086) (lf 6376054855) (lf 6376054855)) (lf 3522845)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455200006170) (lf 9127264264) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 1107982273275691056) (lf 15101321431) (lf 15101321431)) (lf 3342681)) (node (node (lf 1302559) (lf 12080021550) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 7674638245168773726220) (lf 1630403) (lf 1630403)) (lf 7986864231) (lf 878288799225069596)))) (node (node (node (node (lf 1597575) (lf 94568939110444) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 114358739402766) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449976939)) (node (node (lf 13624270987) (lf 6641530507245635469328) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 698136016963354636) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 129753378816036) (lf 1712209) (lf 1712209)) (lf 1711431637323710524)) (node (node (lf 792713258540826760) (lf 7896026202248525037592) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1098981675319574692) (lf 891809493645049904) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510256201) (lf 747687701855387684) (lf 6510256201) (lf 6510256201)) (lf 3375413)) (node (node (lf 100615985488007) (lf 7896071241543333707806) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 8707610875103090622472) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 1062963868517138488) (lf 827459) (lf 827459)) (lf 3195245))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (node (lf 126456052375714) (lf 8265006136212335362102) (lf 126456052375714) (lf 126456052375714)) (node (lf 57729796874309) (lf 1044913185855307790) (lf 57729796874309) (lf 57729796874309)) (lf 7986913395)) (node (node (lf 95117487743109) (lf 94567664025616) (lf 95117487743109) (lf 95117487743109)) (node (lf 91276186993368266130636814) (lf 738675560569667598) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329702032) (lf 11811618864) (lf 123159329702032) (lf 123159329702032)) (lf 3195139)) (node (node (lf 46731190509587) (lf 7084261378811794538524) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 1071964473856475204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 8707908128071660404772) (lf 1827019) (lf 1827019)) (lf 3440961)) (node (node (lf 3825410071) (lf 1008900880973807660) (lf 3825410071) (lf 3825410071)) (node (lf 4228243487) (lf 1098953083654176776) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 9445804952201567518828) (lf 1925283) (lf 1925283)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 1008916280780783688) (lf 10134560903) (lf 10134560903)) (node (lf 7046832165) (lf 116561118134336) (lf 7046832165) (lf 7046832165)) (node (lf 128106595131529) (lf 135249863294996) (lf 128106595131529) (lf 128106595131529)) (lf 2023543)) (node (node (lf 81604190059559036492267526) (lf 105562780467216) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362477585) (lf 11007123492) (lf 4362477585) (lf 4362477585)) (node (lf 134704470319301) (lf 17180917816) (lf 134704470319301) (lf 134704470319301)) (lf 3457297)) (node (node (lf 117108525703317) (lf 98966515908636) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655833) (lf 81372987424776) (lf 3825655833) (lf 3825655833)) (node (lf 761885) (lf 8560181054193896308774) (lf 761885) (lf 761885)) (lf 3490125)) (node (node (lf 1269907) (lf 7896107278036934131756) (lf 1269907) (lf 1269907)) (node (lf 141300197728433) (lf 90169349013516) (lf 141300197728433) (lf 141300197728433)) (lf 15638241445) (lf 711652308504789016))) (node (node (node (lf 110510650499207) (lf 15033172003) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416811) (lf 698139315229851656) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 738672806019235862) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871)) (node (node (lf 26939175837705) (lf 8264852997332330070040) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864371) (lf 792723704772952100) (lf 64325255864371) (lf 64325255864371)) (node (lf 7986667543) (lf 129756331606096) (lf 7986667543) (lf 7986667543)) (lf 3473695)) (node (node (lf 47830836387863) (lf 8264916051025648255006) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 127552476479496) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 7674737344151785357360) (lf 14967038111) (lf 14967038111)) (lf 3473755)) (node (node (lf 10551960982613777399822) (lf 1008906378532012078) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 1152998479011184652) (lf 46734412161093) (lf 46734412161093)) (lf 16040927463) (lf 85767007789084))))) (node (node (node (node (node (lf 548869) (lf 1008913529384468508) (lf 548869) (lf 548869)) (node (lf 999903581552459926) (lf 12885426222) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 5534689832924518449166) (lf 117111478853765) (lf 117111478853765)) (lf 16040911047)) (node (node (lf 110511187435657) (lf 5829855753602429288464) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 792718755695558664) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 936831191234314262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17248985321)) (node (node (lf 10035389090457605750792) (lf 774702703892070424) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 1062939682415673380) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951430) (lf 130857453863016) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326245)) (node (node (lf 100615582834835) (lf 10603577374) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 6125057697579801018376) (lf 1466523) (lf 1466523)) (node (lf 8657838161) (lf 9003056039848619868208) (lf 8657838161) (lf 8657838161)) (lf 3408225))) (node (node (node (lf 1597587) (lf 1008913530458210348) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 7822320306140008218676) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 738668407972724750) (lf 1646665) (lf 1646665)) (lf 7315742797)) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 792718755963994124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416017) (lf 96768163708966) (lf 5436416017) (lf 5436416017)) (lf 140753998954686)) (node (node (lf 936845489248239752) (lf 7822284261949826400280) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 107762541953080) (lf 1499191) (lf 1499191)) (node (lf 1549285556453179416) (lf 8560081973902582349860) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3408183)) (node (node (lf 7895918115861830975622) (lf 1008893184392658974) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559197) (lf 7305703361494888349704) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1099008059235991608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3228021))) (node (node (node (lf 13221666949) (lf 954863187500105782) (lf 13221666949) (lf 13221666949)) (node (lf 3825524773) (lf 12214435894) (lf 3825524773) (lf 3825524773)) (node (lf 7047094345) (lf 82473304375316) (lf 7047094345) (lf 7047094345)) (lf 16309182643)) (node (node (lf 774698310208405636) (lf 9664053264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943849737030778894) (lf 891797947900542990) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309215443) (lf 129754184122416) (lf 16309215443) (lf 16309215443)) (lf 3350935)) (node (node (lf 29139004465157) (lf 7822194192156302082076) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968320663) (lf 1062963871671484496) (lf 135801968320663) (lf 135801968320663)) (node (lf 999920077649821850) (lf 7674638259462424887334) (lf 999920077649821850) (lf 999920077649821850)) (lf 3195205)) (node (node (lf 84122774184073) (lf 7379517379178834346028) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564855) (lf 9445615746041636225032) (lf 1564855) (lf 1564855)) (lf 7315726437) (lf 3539325))) (node (node (node (lf 13355835527) (lf 117660831105100) (lf 13355835527) (lf 13355835527)) (node (lf 7046897713) (lf 116561655005256) (lf 7046897713) (lf 7046897713)) (node (lf 1044945627757707400) (lf 8560036929110215540756) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13798700558169410289718)) (node (node (lf 79174434898054) (lf 116557896908816) (lf 79174434898054) (lf 79174434898054)) (node (lf 12886352016) (lf 1269816) (lf 12886352016) (lf 12886352016)) (node (lf 990909030104334484) (lf 130855037943876) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326231)) (node (node (lf 117108525670533) (lf 7896071240443822080028) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 675614714654539784) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 9445795906519405789222) (lf 1826911) (lf 1826911)) (lf 3539279)) (node (node (lf 85837127663780156267462668) (lf 7896161321232462676012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441922736) (lf 114358605185036) (lf 140750441922736) (lf 140750441922736)) (lf 16443547813) (lf 864774695835664408)))) (node (node (node (node (lf 1138821) (lf 878296495940796446) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 123151745384494) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9445408583757311688718) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959)) (node (node (lf 900803497552822404) (lf 6715299469142098378768) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421238059478307651596) (lf 936833943771676680) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436399631) (lf 8560181045397803286550) (lf 5436399631) (lf 5436399631)) (lf 17181884648)) (node (node (lf 97316511015049) (lf 963853888912736280) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593337364) (lf 882796796832153638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 130857722298476) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3457325)) (node (node (lf 118208171548823) (lf 98966650126366) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575925) (lf 8707601867903835865096) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942032) (lf 1062957271447273528) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 5100822574) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682161262724) (lf 8265096207105371308084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 747675607227482126) (lf 40136939708425) (lf 40136939708425)) (lf 15906717924)) (node (node (lf 42334217805837) (lf 711647911062257680) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349415) (lf 936833944040112140) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750363153) (lf 114360350015526) (lf 53331750363153) (lf 53331750363153)) (lf 8657838145)) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 130852286480440) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 1062939679261130788) (lf 761931) (lf 761931)) (lf 3391803)) (node (node (lf 7896026205551422750854) (lf 117658348077086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864795044384964764) (lf 9002803816279254106120) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876131) (lf 8560181070686570725444) (lf 1876131) (lf 1876131)) (lf 3277175))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (node (lf 3288653833) (lf 123157516910646) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147973) (lf 96766955749396) (lf 128106595147973) (lf 128106595147973)) (lf 13724904574675183108148)) (node (node (lf 1171471) (lf 7084369458605781860368) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 9932333076) (lf 26941189365777) (lf 26941189365777)) (node (lf 5704933445) (lf 13153894456) (lf 5704933445) (lf 5704933445)) (lf 3547567)) (node (node (lf 86321931657363) (lf 819740897712652316) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986125593821334) (lf 76974940848136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794717) (lf 882796790993584166) (lf 794717) (lf 794717)) (lf 3342661)) (node (node (lf 84122707067016) (lf 100067101294636) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806208975238779568176) (lf 8560226073697495678984) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315693637) (lf 954870333050617872))) (node (node (node (lf 7305658333200028598407) (lf 1008922877850550356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 14362001484) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 891794094777892884) (lf 15772246155) (lf 15772246155)) (lf 16577880247)) (node (node (lf 1187857) (lf 702645107840745496) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 13959913552) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 114362497499206) (lf 1761367) (lf 1761367)) (lf 3440925)) (node (node (lf 7822122132367603810436) (lf 963856087936237596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516139) (lf 90169080578056) (lf 516139) (lf 516139)) (node (lf 778327) (lf 1044931877552980016) (lf 778327) (lf 778327)) (lf 3211609)) (node (node (lf 990895282651873428) (lf 123156845821996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 135249326424076) (lf 614467) (lf 614467)) (lf 7986815079) (lf 10939990040)))) (node (node (node (node (lf 1138823) (lf 1008913529518686238) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 14227767342) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 9529917454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257865)) (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577771) (lf 1098963530357309448) (lf 130304007577771) (lf 130304007577771)) (node (lf 12322848423588385046542) (lf 108862657576996) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1711438234930479164)) (node (node (lf 114908697043081) (lf 98966247473176) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996881045) (lf 96760781733915) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510272585) (lf 135256305746036) (lf 6510272585) (lf 6510272585)) (lf 3457327)) (node (node (lf 100615985488019) (lf 7379562407478526738462) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 747672308692598792) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668560) (lf 1062958370958917688) (lf 140752589668560) (lf 140752589668560)) (lf 3211625))) (node (node (node (lf 9463472261) (lf 900818886352986164) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 864791189114060854) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528713) (lf 792711603501269006) (lf 4899528713) (lf 4899528713)) (lf 15906668716)) (node (node (lf 95117487743115) (lf 7084324422609508073488) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060943) (lf 1153006726154289164) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027391120) (lf 134151559610406) (lf 14027391120) (lf 14027391120)) (lf 17248821441)) (node (node (lf 7748434236364146507923) (lf 8265105198911463276568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 936856485035114564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 9445615761434799013924) (lf 1810635) (lf 1810635)) (lf 3350935)) (node (node (lf 1677910037) (lf 94563100639276) (lf 1677910037) (lf 1677910037)) (node (lf 4362592287) (lf 936823494652919816) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 8560226107782356140102) (lf 1892515) (lf 1892515)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 12886237248) (lf 4764917767) (lf 4764917767)) (node (lf 7046750217) (lf 954868679756578880) (lf 7046750217) (lf 7046750217)) (node (lf 128106595147913) (lf 114359142055956) (lf 128106595147913) (lf 128106595147913)) (lf 16443547829)) (node (node (lf 2080497675) (lf 864770298393133072) (lf 2080497675) (lf 2080497675)) (node (lf 4362477613) (lf 936833944576983060) (lf 4362477613) (lf 4362477613)) (node (lf 7852433429) (lf 15838576696) (lf 7852433429) (lf 7852433429)) (lf 3244301)) (node (node (lf 117108525670547) (lf 7822230220953321111580) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 6124958618387998687240) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 1062940778772758566) (lf 6241820701) (lf 6241820701)) (lf 3293511)) (node (node (lf 253979) (lf 105564659515436) (lf 253979) (lf 253979)) (node (lf 11806492703664705568816) (lf 7674485122781442850828) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 15906709733) (lf 9664225296))) (node (node (node (lf 4899151881) (lf 14362632278) (lf 4899151881) (lf 4899151881)) (node (lf 1053936882281627786) (lf 123159664394326) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 108861718052886) (lf 42336231399437) (lf 42336231399437)) (lf 16577781975)) (node (node (lf 26939175854089) (lf 85772107743256) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308953267) (lf 16510050422) (lf 16308953267) (lf 16308953267)) (node (lf 6376054807) (lf 135253218738246) (lf 6376054807) (lf 6376054807)) (lf 3359007)) (node (node (lf 7822230220957885309060) (lf 8265105201110486532124) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 107761266884616) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 7305793455477668479024) (lf 1843423) (lf 1843423)) (lf 3359067)) (node (node (lf 10551816850382935736334) (lf 100060658843694) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663171) (lf 8560081960708442816524) (lf 1663171) (lf 1663171)) (lf 7986798663) (lf 878296495806578716)))) (node (node (node (node (lf 1204363) (lf 107213926809644) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 100067638165556) (lf 3557138469) (lf 3557138469)) (node (lf 963880284776317062) (lf 127552879132686) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040960235)) (node (node (lf 7453250302387237781643) (lf 6715317483540607893520) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 698139315498287116) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448841) (lf 130852890460196) (lf 5436448841) (lf 5436448841)) (lf 17249001711)) (node (node (lf 936828446616682632) (lf 8264961083723387158552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1098981675319574676) (lf 936845489918836784) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510256153) (lf 7305658340891777351716) (lf 6510256153) (lf 6510256153)) (lf 3391797)) (node (node (lf 118208171532423) (lf 105563719991326) (lf 118208171532423) (lf 118208171532423)) (node (lf 499757) (lf 9002758780282980319240) (lf 499757) (lf 499757)) (node (lf 827427) (lf 1098992666072973368) (lf 827427) (lf 827427)) (lf 3342701))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 126455045701766) (lf 105565330604086) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535120437257) (lf 9002902898769591320590) (lf 44535120437257) (lf 44535120437257)) (lf 7852679219)) (node (node (lf 95118293082253) (lf 864770297587679248) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122169894) (lf 747682759824424974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 107763951239216) (lf 1728595) (lf 1728595)) (lf 3219847)) (node (node (lf 15944596496389) (lf 8264852999531353325596) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730988573316399126) (lf 936857584546742342) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 9445777891021384646692) (lf 1826971) (lf 1826971)) (lf 3473729)) (node (node (lf 1677893641) (lf 11543101484) (lf 1677893641) (lf 1677893641)) (node (lf 12953575607) (lf 1152996279987929096) (lf 12953575607) (lf 12953575607)) (lf 1990851) (lf 3416479))) (node (node (node (lf 11208302727) (lf 13422362691) (lf 11208302727) (lf 11208302727)) (node (lf 3825508361) (lf 117660629778496) (lf 3825508361) (lf 3825508361)) (node (lf 128107132035209) (lf 140747421515796) (lf 128107132035209) (lf 128107132035209)) (lf 65428660084791)) (node (node (lf 87420906365067) (lf 7822320286348798918672) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766673) (lf 11140382747) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 108864805060676) (lf 117112149942421) (lf 117112149942421)) (lf 3490065)) (node (node (lf 99516071190661) (lf 7084369465202851627036) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 6124985639985762959368) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 8707800042780114944038) (lf 15101305045) (lf 15101305045)) (lf 3359055)) (node (node (lf 1269899) (lf 109962706092076) (lf 1269899) (lf 1269899)) (node (lf 106115624304816) (lf 96766418878476) (lf 106115624304816) (lf 106115624304816)) (lf 16443613413) (lf 810737553325326360))) (node (node (node (lf 110511187370119) (lf 15033720928) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964941) (lf 698140414741495816) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625501773) (lf 747680005273993238) (lf 59929625501773) (lf 59929625501773)) (lf 135805189939383)) (node (node (lf 44531361882121) (lf 86871619387416) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 90170355810340) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 130855843250256) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490079)) (node (node (lf 47832447000599) (lf 94568603549726) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564851) (lf 129751499767816) (lf 1564851) (lf 1564851)) (node (lf 1826975) (lf 8560181059691454447664) (lf 1826975) (lf 1826975)) (lf 3490139)) (node (node (lf 86441664369572064459407374) (lf 12214255662) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943860034904130) (lf 8707800028486463782924) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16577798375) (lf 107212853313564))))) (node (node (node (node (node (lf 548883) (lf 10940022812) (lf 548883) (lf 548883)) (node (lf 999903581552459918) (lf 109956263641134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276696404162) (lf 81373390077966) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040911015)) (node (node (lf 684626317392527492) (lf 6346364587667236257808) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90671650296583557193433100) (lf 85221278416904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 1062931982679736342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140753999134952)) (node (node (lf 79724190736521) (lf 94568200896536) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 1071946881670430756) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 134155988795496) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326247)) (node (node (lf 118207768879251) (lf 7084360459103108497438) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 6493992579054663139336) (lf 1400987) (lf 1400987)) (node (lf 12987084341976450695248) (lf 9076843016143592292400) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 11544059948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 109963242962996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 8707601871202370748430) (lf 44535120453701) (lf 44535120453701)) (lf 7315742765)) (node (node (lf 42333143965709) (lf 6715326490739862650896) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 85221546852364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223377) (lf 11140530214) (lf 6510223377) (lf 6510223377)) (lf 140753462083774)) (node (node (lf 1543675923) (lf 8265006119719660945432) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 108862053597240) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054145536024) (lf 8707655926492527198244) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3424567)) (node (node (lf 7896026205551489900690) (lf 10603823134) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12685058221) (lf 7674638242969750470664) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1153051255569743928) (lf 1892581) (lf 1892581)) (lf 3162487))) (node (node (node (lf 13221798021) (lf 963870381587324982) (lf 13221798021) (lf 13221798021)) (node (lf 2617548809) (lf 116560447045686) (lf 2617548809) (lf 2617548809)) (node (lf 5436416009) (lf 6493929535256949604372) (lf 5436416009) (lf 5436416009)) (lf 1108019665060905138)) (node (node (lf 774704907479523466) (lf 7084360451406527102992) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 936833944174329870) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 130853695766576) (lf 14430134419) (lf 14430134419)) (lf 3449251)) (node (node (lf 46732801187861) (lf 7895981168451274506268) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 1071971070926241872) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 8560081975002093977638) (lf 1810525) (lf 1810525)) (lf 3227973)) (node (node (lf 84122707067016) (lf 819749695282135084) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564831) (lf 7674737322161552801800) (lf 1564831) (lf 1564831)) (lf 7852597349) (lf 3383707))) (node (node (node (lf 11208417415) (lf 1335372) (lf 11208417415) (lf 11208417415)) (node (lf 7046832137) (lf 117661166649416) (lf 7046832137) (lf 7046832137)) (node (lf 1044949476249747592) (lf 792714902036152340) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1684411688424226870)) (node (node (lf 86871083442314) (lf 117657408552976) (lf 86871083442314) (lf 86871083442314)) (node (lf 1466419) (lf 13153894427) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 134153572876356) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3408153)) (node (node (lf 117110136348821) (lf 105563585773596) (lf 117110136348821) (lf 117110136348821)) (node (lf 499763) (lf 7674521149379438624776) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 882802288551723056) (lf 6510338135) (lf 6510338135)) (lf 3424597)) (node (node (lf 103914386137229) (lf 8265096202707324796972) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441906352) (lf 127552744914956) (lf 140750441906352) (lf 140750441906352)) (lf 15369543845) (lf 83567984533528)))) (node (node (node (node (lf 1204357) (lf 900806791725080606) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 622638) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 90169483231246) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9076870068535266164902)) (node (node (lf 900803498022609030) (lf 7379382255796850196496) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90673421238057828838834188) (lf 1044920334828765192) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747471) (lf 91270471270436) (lf 7449747471) (lf 7449747471)) (lf 17181868264)) (node (node (lf 114908697059465) (lf 10200924184) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 891803996086911014) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510272597) (lf 135255768875116) (lf 6510272597) (lf 6510272597)) (lf 3506477)) (node (node (lf 100615582834823) (lf 819741998700740638) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362575917) (lf 9002749773083725561864) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 1098986069003108408) (lf 123709958095056) (lf 123709958095056)) (lf 3195235))) (node (node (node (lf 4630618117) (lf 376867) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 8707610878401625505806) (lf 5436416071) (lf 5436416071)) (lf 130307833233580)) (node (node (lf 81000833945388945089052676) (lf 7822131135164449013776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189349391) (lf 1044920335097200652) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085524113) (lf 127554489745446) (lf 123709085524113) (lf 123709085524113)) (lf 2105569)) (node (node (lf 14161191059) (lf 10201169944) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 134150821412920) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765570287955020955674) (lf 1098968476816965668) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3440955)) (node (node (lf 1253401) (lf 123155906297886) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 9076590792574226530312) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 9002902928456405270596) (lf 1925351) (lf 1925351)) (lf 3309943))) (node (node (node (lf 1543626759) (lf 13087719478) (lf 1543626759) (lf 1543626759)) (node (lf 7046832167) (lf 900825483691229248) (lf 7046832167) (lf 7046832167)) (node (lf 110514274869385) (lf 9932570644) (lf 110514274869385) (lf 110514274869385)) (lf 16443662549)) (node (node (lf 25840603766799) (lf 7822239221555506102288) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362477615) (lf 10403086356) (lf 4362477615) (lf 4362477615)) (node (lf 5704933397) (lf 13288128568) (lf 5704933397) (lf 5704933397)) (lf 3211529)) (node (node (lf 99516071190675) (lf 1008892084880785436) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220062870) (lf 8707493781512778776584) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321693) (lf 891803990382542886) (lf 6510321693) (lf 6510321693)) (lf 3162439)) (node (node (lf 10268885128) (lf 7822284272944942678060) (lf 10268885128) (lf 10268885128)) (node (lf 96718788228421268288241712) (lf 8707908112678497615880) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7315693605) (lf 963877532305375248))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (node (lf 7181033515) (lf 15033172044) (lf 7181033515) (lf 7181033515)) (node (lf 128656485138570) (lf 1044916484390191124) (lf 128656485138570) (lf 128656485138570)) (lf 2023655)) (node (node (lf 9346855575561) (lf 6641530511643681980440) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 15570526312) (lf 12148170899) (lf 12148170899)) (node (lf 5839151175) (lf 127556637229126) (lf 5839151175) (lf 5839151175)) (lf 3473693)) (node (node (lf 7822230220957885309074) (lf 10469605404) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417835) (lf 91268592222216) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 1062946276330897456) (lf 6376054815) (lf 6376054815)) (lf 3277145)) (node (node (lf 990895282651873420) (lf 98961147199534) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 8707601870102859120652) (lf 680003) (lf 680003)) (lf 7047274567) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 14362001454) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 107761669537806) (lf 127008023060679) (lf 127008023060679)) (lf 15638241481)) (node (node (lf 13624254603) (lf 5829873768000938803216) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 1107970729612066824) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920488879407054862) (lf 114360215797796) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1711438234930348092)) (node (node (lf 114910844559501) (lf 7379517368183718068248) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322458773) (lf 96767425577008) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510272537) (lf 140753998184566) (lf 6510272537) (lf 6510272537)) (lf 3506479)) (node (node (lf 118208171532435) (lf 864777994974527518) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 7674593206973476683784) (lf 4094074909) (lf 4094074909)) (node (lf 140752589652176) (lf 1098987168514752568) (lf 140752589652176) (lf 140752589652176)) (lf 3260777))) (node (node (node (lf 10000343173) (lf 963869282075697204) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 7822284278442500816950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 8560081961807954444302) (lf 57729259986953) (lf 57729259986953)) (lf 1957999)) (node (node (lf 95118293049483) (lf 774698305845559312) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 698139315632504846) (lf 25841409253391) (lf 25841409253391)) (node (lf 15034097808) (lf 135251071254566) (lf 15034097808) (lf 15034097808)) (lf 3162371)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1044942876092203076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 8560181053094384680996) (lf 1810587) (lf 1810587)) (lf 3375425)) (node (node (lf 31337759301641) (lf 954857684640055340) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228309039) (lf 1044909887320424456) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 9003056051943247773766) (lf 1990891) (lf 1990891)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 12885450816) (lf 4765048839) (lf 4765048839)) (node (lf 3825606693) (lf 1008911876090331200) (lf 3825606693) (lf 3825606693)) (node (lf 128107132035269) (lf 127553281785876) (lf 128107132035269) (lf 128107132035269)) (lf 16443416757)) (node (node (lf 25840603750407) (lf 7822284257551779889168) (lf 25840603750407) (lf 25840603750407)) (node (lf 3288702993) (lf 1044920335634071572) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 16375513144) (lf 64327135043605) (lf 64327135043605)) (lf 3211535)) (node (node (lf 86321931657349) (lf 7896017197248293535772) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 639585917635510280) (lf 4362543159) (lf 4362543159)) (node (lf 761933) (lf 1153012772662345766) (lf 761933) (lf 761933)) (lf 3375437)) (node (node (lf 1286299) (lf 900814488574951468) (lf 1286299) (lf 1286299)) (node (lf 11806492703664571351088) (lf 9445372553860781031436) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16443580645) (lf 13087408144))) (node (node (node (lf 79791760533807327459983364) (lf 14362001475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 698134917183275016) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 114359276273686) (lf 59928551710733) (lf 59928551710733)) (lf 16577781943)) (node (node (lf 44531361898505) (lf 6641539518842936737816) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 17180917787) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667591) (lf 140750776959046) (lf 7986667591) (lf 7986667591)) (lf 3408159)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 108860778528776) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 7674728336952530599984) (lf 15101321375) (lf 15101321375)) (lf 3391835)) (node (node (lf 10551960965571011592206) (lf 954863182198259758) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 1062926485121597452) (lf 1728707) (lf 1728707)) (lf 7986798631) (lf 878301993364799516)))) (node (node (node (node (lf 1335435) (lf 94568939356204) (lf 1335435) (lf 1335435)) (node (lf 3557072901) (lf 7896071253637961613364) (lf 3557072901) (lf 3557072901)) (node (lf 1035937878814244998) (lf 129751902421006) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040943819)) (node (node (lf 1155085) (lf 7084252365015470014480) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 10403020812) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 134151425392676) (lf 6510223437) (lf 6510223437)) (lf 17248936127)) (node (node (lf 7674638247921714299016) (lf 100065759117336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1098977826827436180) (lf 1044931880975925296) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5704851481) (lf 8560036937906308562980) (lf 5704851481) (lf 5704851481)) (lf 3424565)) (node (node (lf 118209782210711) (lf 900806791993557022) (lf 118209782210711) (lf 118209782210711)) (node (lf 499741) (lf 9445480638052814864392) (lf 499741) (lf 499741)) (node (lf 942183) (lf 1153035862406725688) (lf 942183) (lf 942183)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 109963377180726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028805) (lf 8707800029585975410702) (lf 7047028805) (lf 7047028805)) (lf 16577896691)) (node (node (lf 95118293049477) (lf 79169937850384) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957880799342247591950) (lf 792718756098211854) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839167571) (lf 108863462883376) (lf 5839167571) (lf 5839167571)) (lf 3260675)) (node (node (lf 29139004497941) (lf 86871887822876) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617327796375) (lf 1044943975603830854) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 9445795905419894161444) (lf 1728715) (lf 1728715)) (lf 3506497)) (node (node (lf 3825410069) (lf 810742496027377708) (lf 3825410069) (lf 3825410069)) (node (lf 12953575583) (lf 7305793433487435923464) (lf 12953575583) (lf 12953575583)) (lf 1990819) (lf 3441021))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (node (lf 7046897701) (lf 123158187999296) (lf 7046897701) (lf 7046897701)) (node (lf 1044949476249747652) (lf 747678905762365460) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 65427854778423)) (node (node (lf 87420906365063) (lf 109960827043856) (lf 87420906365063) (lf 87420906365063)) (node (lf 12886352044) (lf 11141341222) (lf 12886352044) (lf 12886352044)) (node (lf 134705007206597) (lf 114362363281476) (lf 134705007206597) (lf 134705007206597)) (lf 3178773)) (node (node (lf 117108257235077) (lf 8264961085922410414108) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 6493920521460625080328) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 8707908129171172032550) (lf 15101304989) (lf 15101304989)) (lf 3408207)) (node (node (lf 1286173) (lf 954857684640301100) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151792) (lf 9395699724) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906676933) (lf 819744752580083736))) (node (node (node (lf 84122371432581) (lf 15033172035) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 10402988040) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 792716001547780118) (lf 59928820162573) (lf 59928820162573)) (lf 17249001717)) (node (node (lf 44533509398541) (lf 774702701878804504) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412501) (lf 882795697320525860) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 135253889826896) (lf 118211661586583) (lf 118211661586583)) (lf 3522847)) (node (node (lf 47832447049751) (lf 864777994169073694) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 130851011411976) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 8560226095687728234544) (lf 1843297) (lf 1843297)) (lf 3539291)) (node (node (lf 105014031999119) (lf 954868679756480558) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926090784102505085681668) (lf 8781587004781436207116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15638257863) (lf 954852741669879836))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10469531676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 13422362670) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 954873085387358340) (lf 666610813934665742) (lf 954873085387358340) (lf 954873085387358340)) (lf 16577781959)) (node (node (lf 7379382255801213173892) (lf 684626311284719632) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651620) (lf 882790748243132424) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939107644646129676) (lf 1071939182068695062) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17181884660)) (node (node (lf 97316511015053) (lf 819738698689396760) (lf 97316511015053) (lf 97316511015053)) (node (lf 93089501971846011145191444) (lf 792724804284579878) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108007568553951382) (lf 135255500439656) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3375405)) (node (node (lf 87421443301511) (lf 810734799445983262) (lf 87421443301511) (lf 87421443301511)) (node (lf 855787295240175770) (lf 738665109437841416) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 141302345490641) (lf 891820483057057848) (lf 141302345490641) (lf 141302345490641)) (lf 3514795))) (node (node (node (lf 1089541) (lf 11543273516) (lf 1089541) (lf 1089541)) (node (lf 1026919682631049378) (lf 12080218164) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4899528773) (lf 9445471634152094990350) (lf 4899528773) (lf 4899528773)) (lf 7315497005)) (node (node (lf 42334217707533) (lf 7084261372214724771856) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 882790748511567884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 107763280150566) (lf 53331750395977) (lf 53331750395977)) (lf 135255903944894)) (node (node (lf 3422724115) (lf 105563317338136) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 114359611818040) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549291054011318296) (lf 891802890870915108) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3473719)) (node (node (lf 7896026202252887867526) (lf 116558836432926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058205) (lf 8560081958509419560968) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1153055653616320568) (lf 1925349) (lf 1925349)) (lf 3211639))) (node (node (node (lf 1006706695) (lf 1008913531129298998) (lf 1006706695) (lf 1006706695)) (node (lf 7046750245) (lf 8265105215404137693238) (lf 7046750245) (lf 7046750245)) (node (lf 7047028745) (lf 675621311724306452) (lf 7047028745) (lf 7047028745)) (lf 2007157)) (node (node (lf 774704907278172292) (lf 7822230214356251344912) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719405) (lf 1044920335231418382) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 135251742343216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 94568469331996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220161190) (lf 1062977065811017832) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 8707655927592038826022) (lf 6510321749) (lf 6510321749)) (lf 3260741)) (node (node (lf 84122707067016) (lf 7822239236948668891180) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 8560181037701221892104) (lf 1581121) (lf 1581121)) (lf 7047258181) (lf 79169937760272))) (node (node (node (lf 13355901063) (lf 622659) (lf 13355901063) (lf 13355901063)) (node (lf 7046897673) (lf 123158724870216) (lf 7046897673) (lf 7046897673)) (node (lf 1044949476249731208) (lf 7674638249566820237332) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023667)) (node (node (lf 86871083442310) (lf 123154966773776) (lf 86871083442310) (lf 86871083442310)) (node (lf 3691421747) (lf 13154607172) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 135253084520516) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3375389)) (node (node (lf 117110136283269) (lf 7822320292945868685340) (lf 117110136283269) (lf 117110136283269)) (node (lf 499755) (lf 9002686722688942260232) (lf 499755) (lf 499755)) (node (lf 794719) (lf 891809487940681776) (lf 794719) (lf 794719)) (lf 3424599)) (node (node (lf 846763051944411276) (lf 116559775957036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 129751768203276) (lf 565315) (lf 565315)) (lf 1892455) (lf 954852741401444376)))) (node (node (node (node (lf 1335429) (lf 954852741804097566) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 963886874261880878) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 91268994875406) (lf 1630279) (lf 1630279)) (lf 1908841)) (node (node (lf 900803498022609028) (lf 7822104113566684741648) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 90673421238059478307602444) (lf 1062934733338279944) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449665551) (lf 96768029491236) (lf 7449665551) (lf 7449665551)) (lf 8658002029)) (node (node (lf 114910844559503) (lf 7379508360984463310872) (lf 114910844559503) (lf 114910844559503)) (node (lf 99517816152213) (lf 1062940781927301158) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167561) (lf 140753327095916) (lf 5839167561) (lf 5839167561)) (lf 3359023)) (node (node (lf 118207768879239) (lf 8264961087021922041886) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362575901) (lf 9445471630853560107016) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668572) (lf 1153029265336860728) (lf 140752589668572) (lf 140752589668572)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 1335342) (lf 4630683653) (lf 4630683653)) (node (lf 3691372583) (lf 117659824472116) (lf 3691372583) (lf 3691372583)) (node (lf 57729796874311) (lf 9002758783581515202574) (lf 57729796874311) (lf 57729796874311)) (lf 130307833233580)) (node (node (lf 81000834017446539126980612) (lf 86871082516496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 1062934733606715404) (lf 26941189316623) (lf 26941189316623)) (node (lf 15034097864) (lf 129753513033766) (lf 15034097864) (lf 15034097864)) (lf 2105537)) (node (node (lf 12013723795) (lf 7896161310237346398232) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 140747891277880) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 7305793448880598712356) (lf 1827037) (lf 1827037)) (lf 3473723)) (node (node (lf 13745439023113) (lf 819749693805674540) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 882780298319167496) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 8560226106682844512324) (lf 1990887) (lf 1990887)) (lf 3342711))) (node (node (node (lf 4764852231) (lf 954868679756505152) (lf 4764852231) (lf 4764852231)) (node (lf 3825524745) (lf 7822320312737077985344) (lf 3825524745) (lf 3825524745)) (node (lf 128107132035271) (lf 107762072190996) (lf 128107132035271) (lf 128107132035271)) (lf 16443662517)) (node (node (lf 2080514063) (lf 100065222246416) (lf 2080514063) (lf 2080514063)) (node (lf 3288719377) (lf 747682760227078164) (lf 3288719377) (lf 3288719377)) (node (lf 7852433477) (lf 13959299128) (lf 7852433477) (lf 7852433477)) (lf 3260681)) (node (node (lf 117108257235091) (lf 10469359644) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 78074452492296) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820749) (lf 936839987327336486) (lf 6241820749) (lf 6241820749)) (lf 3211591)) (node (node (lf 10268868744) (lf 7896071249239915102252) (lf 10268868744) (lf 10268868744)) (node (lf 11806492703664705601592) (lf 9445777875628221857800) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7852564549) (lf 1008913528579162128))) (node (node (node (lf 1677860873) (lf 14227767363) (lf 1677860873) (lf 1677860873)) (node (lf 11611234443) (lf 117661971955796) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162635) (lf 91269531746326) (lf 59928820162635) (lf 59928820162635)) (lf 2023639)) (node (node (lf 26939175854093) (lf 7379400274593406222360) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308936883) (lf 15838961772) (lf 16308936883) (lf 16308936883)) (node (lf 5839151127) (lf 129755660517446) (lf 5839151127) (lf 5839151127)) (lf 3490077)) (node (node (lf 7822230218758660702340) (lf 8265096193911231774748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 352283) (lf 96766150443016) (lf 352283) (lf 352283)) (node (lf 778271) (lf 1071953475719856176) (lf 778271) (lf 778271)) (lf 3293529)) (node (node (lf 8117414155484147122316) (lf 1008905279020367918) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 7674593209172499939340) (lf 1614019) (lf 1614019)) (lf 7047274535) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 15033172014) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 108861181181966) (lf 118210990497927) (lf 118210990497927)) (lf 128108541542600)) (node (node (lf 11476787339) (lf 702640709794234384) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 1153006725885853704) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879407022094) (lf 127554355527716) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1711438234393477180)) (node (node (lf 114910844559497) (lf 7822239225953552613400) (lf 114910844559497) (lf 114910844559497)) (node (lf 846776247694688404) (lf 882802294390292528) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5839069209) (lf 6494001601647080685604) (lf 5839069209) (lf 5839069209)) (lf 3522863)) (node (node (lf 118209782145171) (lf 7822284265248361283614) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 8560036922513145774088) (lf 499765) (lf 499765)) (node (lf 942181) (lf 1153030364848504888) (lf 942181) (lf 942181)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 1008913530995081268) (lf 11074084997) (lf 11074084997)) (node (lf 100066766635142) (lf 7896071254737473241142) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436416069) (lf 891790796243009550) (lf 5436416069) (lf 5436416069)) (lf 16040935654)) (node (node (lf 86321394720901) (lf 7822194185559232315408) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049777679) (lf 10403037198) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329702032) (lf 140748629475366) (lf 123159329702032) (lf 123159329702032)) (lf 3187075)) (node (node (lf 15944596496403) (lf 123155503644696) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104703966975552176150) (lf 1062957274601717828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 9445624768634053771300) (lf 1827027) (lf 1827027)) (lf 3408193)) (node (node (lf 1677910025) (lf 963864884029014060) (lf 1677910025) (lf 1677910025)) (node (lf 4228309023) (lf 1062924286098341896) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 8781713142954398154832) (lf 1925315) (lf 1925315)) (lf 3375485))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (node (lf 3288637449) (lf 12885524544) (lf 3288637449) (lf 3288637449)) (node (lf 114912455598217) (lf 134150351650836) (lf 114912455598217) (lf 114912455598217)) (lf 1103514964915290292)) (node (node (lf 3154370575) (lf 8265006115321614434320) (lf 3154370575) (lf 3154370575)) (node (lf 35737416605713) (lf 10403102742) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726246480931749908) (lf 16509747256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3408145)) (node (node (lf 99516339658901) (lf 8264952078723155656732) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558553) (lf 5534689829625983565832) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 8707745999584586399782) (lf 6241755165) (lf 6241755165)) (lf 3457357)) (node (node (lf 1302683) (lf 7822320301741961707564) (lf 1302683) (lf 1302683)) (node (lf 141300197744817) (lf 81373255860236) (lf 141300197744817) (lf 141300197744817)) (lf 15638241477) (lf 734172511369134104))) (node (node (node (lf 84122371432583) (lf 14362894422) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 698136016694919176) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 135249997512726) (lf 59928820162629) (lf 59928820162629)) (lf 16577650871)) (node (node (lf 44533509398543) (lf 7895918115857467949080) (lf 44533509398543) (lf 44533509398543)) (node (lf 1482805) (lf 747687708499165220) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 127557308317776) (lf 5839052823) (lf 5839052823)) (lf 3440927)) (node (node (lf 30238650343447) (lf 123155772080156) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 114358336749576) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 8560172052492199690288) (lf 1827031) (lf 1827031)) (lf 3440987)) (node (node (lf 10551960982613777399830) (lf 963870381587218478) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 1098955282677432332) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 900827138327379996)))) (node (node (node (node (lf 1597579) (lf 107213927055404) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 8265006135112823734324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 130851414065166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943787)) (node (node (lf 24740957888523) (lf 702640711807500304) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936768500368374268044) (lf 738675560435449868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448785) (lf 135250937036836) (lf 5436448785) (lf 5436448785)) (lf 140753999085790)) (node (node (lf 936845489248256140) (lf 7379562404179991855128) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857884217955877012) (lf 1062946279485440048) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510157849) (lf 8707610890496253411364) (lf 6510157849) (lf 6510157849)) (lf 3522869)) (node (node (lf 118209782145159) (lf 109961766567966) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 792708304966385672) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1062977062656868408) (lf 843843) (lf 843843)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 954863182198439990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899512329) (lf 8707908115977032499214) (lf 4899512329) (lf 4899512329)) (lf 16443662547)) (node (node (lf 6346382602072256233604) (lf 954842291477266448) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169870) (lf 85221681070094) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 114361021104176) (lf 14430150867) (lf 14430150867)) (lf 3285391)) (node (node (lf 46731190542357) (lf 6641602571436743295004) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418967) (lf 1071965573368102982) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 9445804912619148918820) (lf 1728667) (lf 1728667)) (lf 3522881)) (node (node (lf 3825410057) (lf 8264952087519248678956) (lf 3825410057) (lf 3825410057)) (node (lf 1581247) (lf 7674728314962298044424) (lf 1581247) (lf 1581247)) (lf 8929278100447367282850) (lf 3473789))) (node (node (node (lf 10134610055) (lf 116561319460940) (lf 10134610055) (lf 10134610055)) (node (lf 7046733833) (lf 954873077803089992) (lf 7046733833) (lf 7046733833)) (node (lf 936859236700815496) (lf 7231871355800711905300) (lf 936859236700815496) (lf 936859236700815496)) (lf 1684411689229664342)) (node (node (lf 711647915559436422) (lf 954842291477512208) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879678096) (lf 11811553307) (lf 11879678096) (lf 11879678096)) (node (lf 134704470204565) (lf 127556503011396) (lf 134704470204565) (lf 134704470204565)) (lf 3195157)) (node (node (lf 117110136316053) (lf 100066027552796) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 82472499068936) (lf 3825639449) (lf 3825639449)) (node (lf 14832803997) (lf 9445777892120896274470) (lf 14832803997) (lf 14832803997)) (lf 3440975)) (node (node (lf 10478164998020038606868) (lf 963864884029259820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140750441922748) (lf 107761535320076) (lf 140750441922748) (lf 140750441922748)) (lf 15906676901) (lf 819738699561877528))) (node (node (node (lf 110510650499205) (lf 15033983072) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 738675560167014408) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 8560081966206000955414) (lf 59928551661581) (lf 59928551661581)) (lf 16577896681)) (node (node (lf 44533509398537) (lf 6641602569237720039448) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 891802896575283236) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 140751448047696) (lf 135804116164759) (lf 135804116164759)) (lf 3195173)) (node (node (lf 84023517546404981246148614) (lf 963857187447619614) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 135249057988616) (lf 1564827) (lf 1564827)) (node (lf 6510338129) (lf 8707800048277673082928) (lf 6510338129) (lf 6510338129)) (lf 3318163)) (node (node (lf 855771350710796430) (lf 963875879145439278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 8707908114877520871436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 954870333855924252))))))
set_option maxRecDepth 524288 in
private def p25299 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cce2ee8ed48ddf1bbc1b887870e611c1639987049d7714c428147499d761d22778c5c50c213bbe042800b01c51b8e35c874e82ff1b8c0bf434d87ce171c1a647779bd60f2a209c3e9082510060348e1686870f9c200423d80ca084c1a1823c882713dc20947678a5a1d9c3d887769ddb02542a14eeb80c6386a774c5fd084638c2773c3f100ce140420f4ee58bfa10761f8805d08393b8e2fc86168f331ed43cc47298f8a1ca41b84ee18ba637fa76fc5b50c6d165e1f381bd0b2d3b761f385969c1f0fc42fe845308391eb61098e0e8ee319dc1a547438386022a274c0350109139e273853109d1165e268802f0a461dac3b787b50efe1d0c3d684010b2e198a371c6e30e661dc276dc6770a11102e1f7840a9db3157c0f44ed78b4e18da76ac3ef007e1022769c74309a21ed43b585269da318643144ecf8b6216cc0124ecd83220732765c61b1d93199c2df404b809617ca763c44b0c2d1e963d987a49d8b006c0634ec38c3618da332c6e90de919860f281708b3b19942ce86608be70fa42f984f508253b061e28ebf8af6080a75ece110e9d3aee308877f0f2d142e1f385cf099e1002284c5090a6e142a714c0691c513ae625f8506869b134420040e787de039a1a5c34b06f60d3275bc00d0012068275ac009034510661f884189d67018c20e43218cde19c40d2431d86420dd418e4eb18ab63abe2b8858c9c1f01a47074ead83163aae2bc85068f4f05642af84e48f1b168c32f878d0f6a1e9a754c52f1d4f0f0c35141a9837e06ec62641a5835200540d244dd8ce21372752cea51d4e325c12d8cd09d4f097c1338c909d4b2de45b8825d16d53a8e09481688c67156c2c646318c66169c3184ea18aaa029c72c862705163a7e3df870b8f3e1c2a74ec26b057d3a6e09481a29d33127c5364e97825205ba74ac16506353a4e04980c29d2337cc1c3864105e904c60eb81310a853a3e35985929d1b038c1378093054d16561f7855b0819164e2ca852f0b251c963d887249d170fbc2f0840d0abe137c1e94e8986861a220f6c1d503d93a1e2ba858c9d0b024c0604e8381260382740c21504de009273fc0170b7d39f61f48055082539ee021816a9cf3084c30285be9cef005400d80e09ceb1ef43b2c7b10ec91c061048701043d39ce1d883cc9ce30e3c1e743ff87ce0ffa3a6c7b30e9939be7378e71195a090464b4e7184b209346464e6f991e33041238ca29cdb04fc6274e6b87ce171c21c83fe8c7f18fc2a14e699cd203f40778c189cd32f4407b8be2819315ec1e286a4818b031400580c89ccf12a4080478b87821e2a732c5770cf21a8a731c1d3076e05dc0fb4e6183a60ee406b81f89cbf0efc3338e5d8d5e1a8a72dc3b10ed939661cd86270d2d395e1c8854b0aca39562c283d10f0a1e1c39e420383ae080a362c5730d620f961df86a487c71b1437b417383a2134c0ef416d82da00340b9408f87ca0dcc1f1408d811e002404646bb8086101a35cc0070d761ae2729c61d08d9108603384209ca3199c35185370c8910861f885010c0e1082727c5d7080939362ec861689bb0f0c35044d989b213742a14e4b842617fc11d4e498caa1a22723c3f1089e17f420f4e4585d60d1a721c04302dd1db61c883d08d7f1afc3b685229c8315f425a4e3f87de084402280249c7b112c71a4e3b8bba103236fc7b50dbd2b2656485429c73179402284088dff1ed437f4e37889e38d62fe8e308e07134449446c38d861c0a04dc1db013538ce05280a7128d382e3ce876c8de7382c379441b87e2106a718c3f1083938a61f88e288d971bf42c286cb0f11388671086f29c5f124c716c6c70df108fe11f86051c5718243534e298c16107211ec6090479389e109823e9c4b04a40d04dc58aba3712711c3a903d538863e287809c3f058c0a9802482bb053c0ae802483d7157c0f54e1d8c0e386e1f884209c3338342c24e1787e2182c2104e1587460f823d4c3a107bd1d163a286d38f521b4a709ca6d0d62295a704c1d51c111d6e3e2875a8dc31e74370471f8d961c7a708c7b50e85383e305823c8ec31ba43c146c78d8e1d82384c7bb0e1138363dc87829c171f143db46c58d8a1d9a3afc7250f621d7a704c3a303d91c063a4877f0e01381e2918e058e861ed43b54e038e3a1ec43754e0183ae076c0704dff8c3618b26fec71d0f621ef26fdc21b144937e610d8c909bef37043e04df580de2dba6f9c215042e0e1a6f8c00b01c137661d78dd89bdf378c1e74ded8d8e1b640804deb8e6e1ba63dd86e88db7378c1e646c98d921b6a098c13104051c6e3dd871a9bd30fcc1fa85429bcf0fc43018067083937960e8855903bd378e3dc87369bc30e9c0ab83d29bbf0b8c1524ddd83da07a41d3816e9bb70afc1b683349bb30b9c19a4dd78ab21a526eac15f039d1e2e0eb81890405039e2f0840a81cb039400980e68e7f1b2c39f47178d961c5a35bc6b70f16168a389c79f0e251c3e3e2870e9ba704a4012420583ae08126e8c4bf09c91ee63dd87b89b9f1cd46e6c7c50de51bee3c386fa9b9702741524dc986ea0d1a6e3c39f07b537161d481ec9b870ec41c781d105920f44051873d03c2370636486ee9b7f074405181e10daf040437487bb0dad0f562b3858483d707540ac81ea87a707540f5436387aa0d8c1e94dbd83a215341c781de9b77074c2b483b303ed) (q (ReplayFast.packedGroup 6 0x29ac2878a689f2f29a47c9c55b0b1d2d3635883bf0aba0e8c0f6811507c11d7e0fd89cb0d6627041a882e70d8a0efc2b986a30c6a196404789e108d207ec4e58499021e1ed44dd897b077208bc2b78b4d06661d7c24a4f918e2e1d8a372c66f13d1070637281c09f1f1d5c3764f8b8c0e1072723c7590f8130fe2f18226987711b42a14c37817607b2372c6e90dc9309614f82710c552ffe0218dd897db010411241fb8f660eec087811705b604543da8e0903f624f44bd89a517da1acc1ef839f1f2a18c417c4bed92f6382449e89a501562fb43188f9097db26944bd863117fd07ee35981151c120b6c08b810f1f1e30940fd8f93183507ee08a82db022e0eec1ef839f0c6207ec7ca8b4d05f2035c50642f98156189c17c4b4d81ae26ea17ccb4d17da096c5fa41fb83f60b6c5068c3f137507ee2b783bb095a0f7c1cf838906ea074c16d8117021e0ee47cb8a6113c2289c1358f99125a3e2c0ba818d032207ec7238e4b14d61bd41a384110d7a19fc61b82f918753e5e1dd84ad07be0e7c16d8117021e11a461f89db13823e5c4828f9986be01cc5aa4f97895a276c2b784991f1605d40c881fb13d21be420886c7092530fe08a810f01562f42612c3bb128e253c4b680d7187e0f7c1cf89590c62086c3138c251f2b17641134e098aba382261fc94712da18c43138c3e9f273e547c68f929f2b0e8c7c9c63101ae28344dd894f01562ffe3138bfe9f1f0eec1ef839f07463e3c06b8631141a26ec4a780ab1f23189c5fa826716993e3e7c8826704ba09445a88f8f16a53e465aa825f04a6308c6158f8f844e08942d2800905513e362ae81ec9f17023c08b81cc9f130eec1ef4e67814e033416581f91cce3e1e36c86f89d37070c74d4f85837a13440178e070685221e44380d711053e0e2ec8f81806e08a2788c4531e213b1e2eb8ec69ba7017c6e94f7f82560bd23bcc0610ef13df62bc82028e570afc389872a9ef7018c77a4f798d8e1dd27bbc0610dc13b7e2d78ede9eeb00f41144f698bca3da27b9c0090455198601d86609ee301042f1831504553dbe24e89369edb00fc2034f6b8bca011420642738c3e09ca7b4c04508153d9e2eb84551da9039e02180e69ecb1d5c3ba4f538bae3d4a7b1c0691c793d860338e349ebf17441ff4f598bfa3d627aec4550c2d3d6e17583489eb3113c7594f578bfa185a7aac0651c953d4e22584089ea3182c1544f4f8a5e141a7a6c18502653d2e02d8e4a9e9317641144f478a6e16327a2c65509cd3d0e2f2822a9e8300e422b80889e7f17941144f3d852e08a279dc1b30d7f014c27b86bf0ea11b8e092809100560fa437180529e7300dc1124e0f80ba383a79bc03908b20222780c72306691de63028e268cc704a47808e9a88270f041a4405380a6104a285c6390a16198c3bc87469e6b0eec1ee4f338c120aa226fc4df08193cc62d6862a9e5f0ef41f047458bf23b0a2e5c5cb012200b414080af0e8a0ffa796c5271c0a0ff26eec3c3070d30366ee8c0c9e570ddc0f64f298b8618426eecddd181a017464a848d1c36180c64d4f278ee61b9a769ced306993c963018e1a9e470f14790c57b040939ae0168e6a9e3f00e478ec5d708113c6e1d183d29e330bb40994f1780b61b8278ac6fd0a5937766ee8c9481cf137c0734f1380ba106a788c05d0f1d3c0e57f85429d43174c30b4dc99b920f72735c4791cd5395e346863d0d1537762458c929bb317742044dbf947a24ac1a98a248f8b02c401247bb87821ed62ba82048f671acc04747b18d5a164a3d5c55d03d11e7e29b84e48dc3181415440078dc2001a3cec60b083d1e3e2fe841e82e715340b947878d56395a3c2c1d51bb91dfe1cc8dbe8efb0e6c750423f842608fa10fc0611e05077e0e881de83e7074c0f941f983a607e2104c209043d07860e881e083c707440f143fb87ce0fea1fec3e707f91d061a78dd883f7074c0fd41f783a607da0fac1d303e908d61058234869b10f41a646fd8e821bf2378c7410de11cc63c387308ef71e1c3c247598f0e1d62360c77f0d811dbe3bf876e8ea71dfc3a947578f3e1d5a36cc79f0db11c763d8871c8e5f1eec39746bd8f761af23b9c7c50ee51c863e287208ef31e743d546d18f6a1b4235ac7b30d69168e3c785a28a5b1df429647758ef214b23b9c7730a591cc63bd852c8e5f1dd429643718e620dc2396c72d06e11cae39783708d7b1cac1b840078d7a001a35ac6b5000d1b0636080069db3075476c4f0f8aba3a1a025c43300953ace1f88eb29ca70fcc7294e618ade398235dc3ef0d7538ee1f78e3a9c9f0fbc7274f0d8bfe39326e2c1d51b8904ce0ec813284e708541394239842608e2236c3f308d9079e0ea81e683d307540f441ef83aa07ba115c2110455089e1088226845308441144237842608da203c3ef080d10361f7840c883f0fc420f42f5842e0bd2263c3f5098d089610882248403075c100420783ae081a0ffc1d703fd375e1ce8dd688130fbc204440587de1012773c6071dcd3c2e0308e4a9ccb0f0c7324e3987de38e2784c38106fa0d1a11dc0250b6208ea783c4bf0a053c160c080249e07042c0444f0181b600923a4c5c70e920d3277fc05b0553084c11d42a385460ddc1544efd826a072277dc50b1c0a149a77cc05d1c353bde3038e30869b00bc1a64ef58c0638c2779c61b0c55) (ReplayFast.packedGroup 6 0x186454d8b33168603f445a4a9b88b6096459a4a8f850211fc4ee88b509a203bc07e8ab5151e2b4a4d9c53f0a6a00e401a84e30f360a0454d847f13ba13444d98ef515a12a6e01c8ae69367109c4ea480b8b9629f23cdca75007200dc01a8aaf153e0964556879b16862a6c55385350a7e138c26889dc8f372a6c55385350a7e116c71b8aa909c6109c2688a628b972a742e6823b06f20e14152879b1366202c2e5826520a62b1a2e5c2650b962cd402282571601172e07c842b0b95202e40582651679202e0ed81d70c0638c42118449101603a41408ac108fe2782405c0f90b96202a4d9c79b136611f41328b40936703e4140806d06f20e14152812311691e6e12b879a920703a4561481b83aa250429a853f028a138c4ee479b8f362066130824b16111e6e13085cd01f207640ed8f7715f638fc7868423157e2c8c2e5c47f0b9518a612a8a848c331864022803914fd1866543803715f9173640c8ad90b9a206459b825704b20aa42ff8a8c8b9b2a7411d8379070a0a9440c8af1155e00e42e68afd08fe26cc158881b15ed173601c82590482173423f8b351c962c2a2e6c2410b9a00d430c802703aa26cc4a08629059e1e6c45a86c300fa206c1048903027a2b3a40ec0e9159120660ed81d91c7e08ec01b8379070a0a9440c8a7504962a8415485ff04ca2ab240cc1db03ae0a0440c847f1366206c0748aa2903714ec1bf8e2b05512066543824b16160aa42ff880b84ca2cd211dc379070a0a945a3881b06f20e14152881d155e07640ed881910162d241588b0f042608ea405c81903b6075c07481d903b62a8c109802507de202a557cb0320a22aba581c27d05022c0a551caa305660abc5884aa38a8214ec29a853f15760ac4564481d86f20e141528b1f103a2a8a40dc379070a0a9440d8b1f1546380440ecaf9050607640ed881d08fa11fc58d8b1707de009410985ab160e102422b8245150538061bc8385054a2d1e0ec81db1c01206e40d81d903b62d1c13f8281153e084401285b70b6218da829c1db03ae03a2700c229042216a40124b4786f20e1415281d903b620944148024903f0ecc1e7481d83b2076c40e881f00492d0e5a1847d08ee2a9a5a1caab08fe2cca405c1d7103e202c06b8ac108fe2a6259bcb370482095c5404b3795ee092c53f4a8f821a380240dc1d903b62abc40d802504222c0c13e8379070a0a94412481b86f20e14152881b161e2a3c1208b02951f16a4114481b83b2076c10980250b52206c5578a8f04522c0a547c3ef166e16a4302827d103e11e45a18259168e095c30b845b151d206e40d827f1051206e2d4881b050220a240dc229153d20660ec81db10362064012505184fe2a7a827c60b00d20aa2826c0ab03c13e3e24e8549015607847c7903ea0971aac2a58def0d2d41262bc8677033a141a823c3af06620f3c39cc7250e71411630e8542a087157c04c85429e8b15347d2416782ce3d12820c1950336009281fc549090940f61e08579033a080a81dc46708be17f470d50398a9a40a281bc3c1031207fa81ac57903160802819c5790316080a818c3c1033207fa817c4a50ace40b62a6902920571d842c2428f8a7a14e42834289851e0d9c14450298732028c0f0502782ae0c72812c5b50cad408e33785770d4540860ac8ed89ff70e9c7fd501f897a1dca800c679200140760ac84e2a03715746f05019877e405e3588706a02b1c8438c50138c1208e2808c26b05961df2807c157039d4036324830aa0171acc1ef5009858a1eca803c3a30d520f7a802c55d0d623ffa801c061046d40060c883489fff15cc2c74ffd8e3a0c227fdc15703cd3fe62ef82289f230afc7c884949f7704d47dd4f9b87323e6c32486f10f863f92383c39f07bd0a1e3948707050d3fde38a82be9feb019411b4ff38ce21a8a391c6bd0e460cc238ac6fb0e293fc61d18f889fdf0e7c7c44fed8ab610427f5c6af011d3fa61d183de9fcf1c3c15f4fe58c4e155434c4fe38ae61ab42c74e598aaa3962360c6491bf9121623484848b471b042d14fe1872e192434a4fdf85ce0d441854fc7875202ec0f3814b02aa30dc2998077004a3a047e3810b01353bf60ba8efc9fbb02e405980249fb70bac18d4fd98db61a527ebcde30d2d3f560af84e49bfb0e5c6fe86949fa71c9437b4fd18bc210227e7c60504713f261d48fc89f9b15cc2c64133898204ca7e5c2451a893f262ae8c369f8f02ec0f382a5053e05542ef822a9f8b0efc7e1c6af0f513f061ce85590c421a5a7dfc15706353ef625f85049f77191c18d4fb9845e0cca7dbc0bb03cd3ed60fd85929f6711a424a4fb18d6612cc2c947278e261c9a7d7c3bf0d5e0f827d6c0671c493eae71684949f530eec1ed4fa78aea1e2a7d2c13d03bd37f66fe830a9f470df41504fa1877e1ac41f041fb83f60b6c3d941fb8d6607ea7cfc16507a507ee0fd8f99873e3d961df83de9e37157478d4b4d8d663e4a3afc55b1f2614dc270448185ce1ca217dc2fb051910462b8858e83f72d341df85730d621a8c36286010ebe18c40fd84ad093219bc20c8f931f3212045318a45145a29bc31383510822364a240c4690a9e3e7c5128959145e0fe40e886270ad612f47b284809f3f153c1c986270c921a643df87c10eae37042408f9b07f225a27cecf8f09053e6e1c9854f015605140f14f9994c2))) (q (q (ReplayFast.packedGroup 6 0x29e40e58597069219fc54984e50636134c18189108b2f05d429d853f0f5a2a2428284f712310cae2f8837f0a6a0e0c29f8a81065629ec54a8a7903662a1455683450396090c19489030b2e186427184d1122d2a562f88a94865717c41958a95955a29d60208902865717c41958aad0b2f0114481432b8be229e45438a75153e2ab448180090cfe2a1454081d906fe0e0c0eb8347152a06ac19585f509d6165a54fc5f106f20e0c556831b05323e5253ac5f10846109c53a8a88951b2a345774a978be229f2546c5f1155e2a3454b8aa0951b2a1454f8a8c955f0a643184aad955229fc540824315092aae3028ec295532aa412d824f15ed2aa6584824515f52a86594825f15f52a5e1338a96953f09741338a7e952f2a3412d8b00951f06440e4481d891e2afa3e6c1c3010918be2ef829d045117c655087cd00b207640eb8a9f042608f42ff8f170c5e2bcc7138ea115e22b9c2f883230846114c54b8ae903463a6c27a81ad1dba2b323e6caa10f9a20745478a9f953e2b72547ca9b006a07641bc81d506fe14d41c1853f0426016c2ff862f1c4e0d2433f831909c205c240ecaa115ae2a7c56e821300b617fc3178ea108a6072440e47cd953e2b7402d8ae1004e2a3c3e64a9f95c609241218a9e954b11740444aa195c62bb412e8263153f2b6454d8ae0951f0a745474a9b806e240a54bc53b0a7e2a462298502951714ec29a858c94eb174c7ab481d8a7614fc0ba85050a6a138c40e8ae8925f180431b481d959a2074573490385323fe240ec4f709a206cc49747c98bfa3b1a3cdc11300660222380c06308c9172e0ed81d700c203a21fbc559073a1a5a0a4cdcf079d001e00381488793186c1bf83830ba639e43358348847719bc28140278f362bb41e4802704760e141bc85d308b6185c2d68701006e2aba1e4c23b0b960f241fb874516810fde1e48ae104c62c9a1e4c81d0792172c31a8027042618bc11683f71662122c55243f783b607641e4821307ee009457085cb1eee2a7407e8479023e1f221fbc81d15c20fdc1e480270b963ddc01b82591572122c57f481d95c20fdc1e48027042607640ed83f1004a00dc12c8ad887ef08ec1e48027042618bc2e587451eee2b8454e838503b20de40ed8b3508f200b440e83f1004a00dc01a829f16022b5413e85d107ee10dc4ea481d958e122c59e45cb95d6009c1e4821303b2076c2e58037004a0fc440e45cb95c2009c1e4890314ea084c317823b070a0de414f8a911ea22a2c54b84790b9601fc4ea842508722cf254bcaa116612a460ec81db07fa009253ac27514ea2a3e01b8b4694eb29d413e8b0104c62bea53aca9f04b22ab2507c5ff1d41240e72583c8903b2bac574848915e11f3656c825515c518be0ec81db07de00e401243fd8b5216dc31743c995c22b741248ae2804f076c0eb8a0f004e0f2459d87cd168a03a42478ac487930ff43cd8a0f004e0f2411d881d120611e453a4903966212243a28b38903b283c3cd8027079208ec1c281d906f2076c0eb8e3f053e3b8440e8b3f091a240a40ec5410a7614d429f81db03ae1224245881c95172a2c55443fd84761e6c507802707920ff43a28a8909122a4253aca7515512a2e2448ab094eb122c8298a9887fb283c1fe8ae114ea0de41c28219053e2a6c54788b494eb283c3cd8027079208ec2a0838506f214ec29a853f15160a7c78185d3091229d2545cae1141e1e6c01383c91516076c0ec8e3f04962a5c5864aa596722a945604a8b95c209845454aa59eee2c2a550c48916712a5e22f8f0c9517122c8298abe94eb37fc582450b84c22c921fecae1004e09845928ae104c2122413a879b141e009c1e4823b1dc22caa09cce110d7204e41fe43c996822cf40ed81d7091603a456340278f362bb411d87451dd22b8450780270a6a38f41bc853b06fe142c1ee858b079209845938b23165e173623c85cc879314d429d858b15562a9455983c90b062972285c02715c2142c1308aa48a17009c5078ae10a160984593450b95c2009c71e850b04c22c8a285c47915c214d429f868309c2098453484cf1659009e5078e3d15422b8453a8a8b15222a1c23c8a9703b607641f88213004a009c34086830f5a385c54a8a93064613ac2f8850a952f2a141bc837f152e0f741e48a56955f0a7c3174aa190322a0457082491509206640c8ae0951f414c08e4a0f8f36283c5764a7784c22ca2507c7cd15c208ec1c283790ba62a3c14f8aaf141e2a845448a91091e414c53b4a0f9522076c0ec8e3f0bfe17f42fd8701150201041588a79152a2a24543853b0a6a14fc28184e309a213d45074aaf95c2414c3e68abb0bfe17f45574abb95c2414c3e6823b0ba62a841548aaf84962c44586848f15752a862278616951f2b845508a8f155e414c57081191587230c46c8ab5859222e2557c37f06f20f6a553c25704c22bea550c7cd1522414c53b848f1c6e2a223e6c23b0c362a843e68aa38ba618b23e6c79b15d91f2e3e6850d0f952a8611d8379070a0a7c2ef8ef2953703fc07c8aaa951f03e454e49b395122a442448a8a90370994570480b80863a8a3cdcae104c62b8a380c1d903b63b3a2e6c58314d908ee11d8ae087ef0fdc211881b0e020ffa2e5c0fd08f222d211dcaef04760de41c282a50a6a14fc2e685cb0f360a044058039006a138c4d9807f151e) (ReplayFast.packedGroup 6 0x1bb2763ce9b1ff53b161108e849d4f191c34a4e9b840a024c5954e9580ca0aa2746c57b0f1539fe04b8b2a9cd305440b080249ccf15bc7314e519b9e07ca71fcdeb07a138ae6e783d09c33373c0fc4b118aaa189c5884e01897a153a48dc3b10766260215dc2bb12361aa4700866d0ce2386211fc23d047e01843174e19957a0b8c70c4e1b847e01847904e1984722c9270bc22f066d380658d8abd142e26b46ffce5b162f1cd457ecdcd1cc12b6650b89ad149629cc0668b36957b0b4450b491b89ba27e40648391142e26b452582d1019a2af43378a730ada246a55ec4dd149603244d6869f0ac6246e0fc8dcd0e6a0d541e546618b4a3b5a15dca310cc21a7434d86a90c6a246c15d8abc8ef31de411f8065040d2af658f839113f20f4439a870f13d6285c1358afc85772c7c31a82eb068e08b44f58a17076209ac72d8ad90575246e34e869b0d520e9431a8a1705a20ec472d87350e6e1c3c48d82e31bfd246e175834714ee08b44bb82bb03aa09a41c346618cc2246c55e8b1f0c6a27ac4d68a17019a09ac3ac4abd85c20f1440e8b430c02263e58f89eb1692186c58b491b9236184c1718e0105c60b644d68a17019a03946198abd06aa263c5254e0185b220743388dff9f9e2c9650b8a4b148f08bc1aa8d4092371a3448d868a931f0e9417583c312670e1c1388636923719bc3008655164923e6499817d11f104c61018131034d191648d8a4702f2263a177c2ef0c892d1630a8b44986f24dc1ab8a4a969321fc43d85be960f2c7c5368b0713d52d0e177864f1ca119862d385ab0b52194c3304b25896a2c945a1840c968f0bb401245db8bb6174c3444b458ca61a223acce6107723fda242c2cb04d60e6c2aa8627014e2b84386875909092d0e59280090072386c2324b4199ee32541238caa807b00f47a449f9876227e259fc1ed07a600ec7494b3d85ae2c1a59dce6917b632fc0788c1093f30ebc4fc4b3981f62f6a59bc17d03e52cd6576831e96670e1c6f982710b7d2cc60728c11165f034406789809657080c102805f01c51c067468b2b0e012cb66e783ca9657015c7464b298036069a593c4b519fd2c962338ef908b92c8e02d82369643033c2b781f8963f0b5c4f54b1d903a24bc0644b1b8af60f143534b1982ca07ba58bca6d096a189c24f8d7e962b0b4472d4a7d8abe29f2588c0a7090b127c2424ae18c4e2b82330c68d0d0e18543304b0f875e37ba586c73f079d2c2e6eb81350c8e139a584c56d03f12c1e1c88e590efa1f0c1b58b058e7e0f42581c3c1070d2c060ba81c895ff00f479e4afd81a20afa54ac3a715292bee0be8af98ada07da57bc15f09cd2bce2ac902895e30d841b14aed87020a9a574c30f054d2b8e17182a28ceb19ac33a85be95c3029c1454add8eb21c3256cc70f0e69104e175841295af0e9c1e94ad58772399a569c9191f8d0f2621f83c895a307548214acf8722412a566c3991f1d2b2621e8ed294f3195453c4ac78bc210124d9c55f1365240e1de8902958b17a47944ab585a22ad2560c3c320012afe25f901c9577127481f4ab9874e3efa559c3951f492abe2eb8f5c95030e645404819873a2062314c05d0c512aa60188f5e954f15447f04aa180b23a6a54fc39b1fc92a5e1d48c36952b157c7cf4a938bb208aa546c3bd0f692a261d181ea89bf178426f4a87808a3cfa542c4591e3d1e76034879c95070ef48194a818aae413253fc5750b1d29f61e981ed0126387a53dc16303dd29e61758e9494ef0e742ac86e90f72077c7dd8dd694eb15cc75347038aae1c0a4d9c1650caa139248cc0bb1ff5245e3388348820707e47c3810280570e9c0f54007812200ac00349118ada05e40fb490385b60f8240ec57b078a1a8a2a7c4690a9e14b240dc52f0a6e19547ea434583120f041a248198ab207823cdc66f0d0d1c0e05281e0875b15bc351869f075a18d47d581f88cc319b4764462f878a07fa19cc36d075e0f2c192c32505710cde19c8369066d079601d81e51d8a1982314c4510f35137e02184de8c33116477245f1806217441a145cb80b204a40e181a68b2f016c799454180be03a229acae7084e2ba2285c0191cfd0f260dd870287070e0c444813f11310e0e0a2814111010c8e70c869683b3180c31b402795de07640138a97103629dc58e40278ba60c8c108832b004e00641c185fb1d9617c453e83c91642098459543c98be20c8c1958a7d004e2064034850b00c2123c1e4450b8a162c621e4cabf04c22af21c1c3830be20c8c1958a7d004e019440c4383870617c453e85ff10310e0e2f88a7d06fe0e0c1a4823910310cae01e862e864717c41918a830c5229fa191c323154e2be2191c25b04ae2c520eccaef151a07641918aaf15510c8e19183c903b214d419543c98bfe1b8400c8065079208e229ac9030012392a191caaf141e172c2a0853b0a6a14fc1918ab90b2e2ae4227848d19290c8e50785cb03b2096c191844f157e1234593432383b2096c2e583228b2f123c781432b960a096c5954323903a2c920ecc32b0be207647aa8a7a83b30cac2ff81d9064608e20ecc32b0bfe17c42cb82390be229d453f8175150a07641bc81d506fe0e0c1a4867f15260c64180861902e2010c54384cf145918661958a0f0be214d429f84e1089611543a289b28b2f2a140dc817506f20dfc29a83830a7e)) (q (ReplayFast.packedGroup 6 0x3ff67fe834aa1430d4c19a4481876a1202741c6ed0db23a0a84fc6791d71380e1ca85531c064032321c643098a0bd2823c2e7069e411a6fec6490aa205046fe4f3d871e3cf24b7c14112dd42762a98df7154d422e1ae8e8515653ff60658ffc961b0c0c586506988d2127c24a5055828a422a7fec22d05791cb67fe872c9ebb0f0c7ae503786ea0d226e4c3c120d12bce1e186711cb90dae1dd86af0ce23722181c39d06050d1681b818920aa0d12142caf30dda1c2c3738dcd01460e74142836b164226b2160c03704550af6160836b0579426e33b81910ee2413c28450998bb20a8a84bc6990c8e1a1a181c6e90f7237941818dd6a12b1ce43a0500d828a403239cc73907950c161828dd68aa70e542a9814503bd424e2ac81450d8142461d783cea11f00d40b44afb876e2bea183c397060e2bca7a1c0451e850c1e09e86eb0e3a0c1a7e9c17d0ada0cd47e981f6a11b015c071508b9c060c2a844c00d002a0212843c6510b7d41762ac839d20ba2062842c01d001e03027d1cfa319a1420e32c8334a10303d45b7507f801205aa61bc0130012030a05fc01f002202fa4c7c3a7131d178e2f18037062d263e0ab898f1ff5249661b8a3906b224925cec251173941f63138a6c935305ec0bb89a8a0f715dc35350799fa60cc22f1c3170bc608a283ac19903260092833c3b71641419616a89ea9f8f0f1474d477d8012038a139c09704e51bee1c683d0811b023450b90650df61aa4833826b0efa29b27bac3c11f8d2cc632a855f20f1263e2f18f75062d1bee37d808d163e41d407582e11662032440e8601125e16d42d3898e966303ac5984ff387863fca2f1c3170bc60c6a83ac6fb14b92c0e1758b02963f2c7c83a8a00a0f305946e846fb811e03ac04682de86e31bec1b84289814e189c1445077806a05aa83ac2d105962742764c0c517cd0a2e764828a8b4708b41a34231846608c42d1507380be0682838c6af047d41be1df904aa0db378c1e8506b9bc6375a554c47715513a7e1cd8a9f1d3e2b82834c579033a081a833c08d13d5419616589eaa0c73b2414243258dea1be435e871306494176378905ca0ab41541a44b8397262e0c12e8b96a0af1c2c142504da09a2dc4652825319a13f2e2fc90569d07127c7414e859bd60f3a741c0d10201348e74180091d09345e16c8a5c970b2e146918fcb174d2e165c2825304be345a830c3b70205417e2a9838f027e077a7d1c24719490f767d183dc970b2e141238b90a07f0ef41ef464f873a1c0a132c26104ca092c6a8408d811a40fc1df8a5c89870e746f242ef898619a432782eea0bb1f0c34c505b8406017c1025059874a058405e81e6998b328c60882b71989415e2fd86a6a07f023481f83a507b629727cfcf9f173941563048061055137c602b8df10109414e75b805901094146263854296db2db412d824f19192db65b6824316d541368268251049e2de2826ccad04ce2db281fd03f20971abc38341c1873a07046f2430f861e0e1a821c7210dcd3bbe02b8eeea07f03ac17150039aaa2e7412d8d209ff309746464ff7845e0d645c94fe585d619c41a34fe180b2069a48dc39d12353f5603286e09beb3f3c80986a08577016c713408d878e023211fc6711039023655e80eb047e0bdc15d808d05c637d449b4fc78cee06741a44fbf82ee0cd258cc55f16313eee2aa847d0d2d3e9680987ad046e01942844f9f971e091c5e74f8f875e0d5c1e74f8785720db41984e1b8af60f1470d4ddb8af6032440e8203040a18d432c81750196376a7afc3910d293d7633c86a69eaf0d9c1e54f51831607227a4c65502be0c7279fc3a515da0c5a79ece3f0e053ca633287029e43334c648828317b93c161c787029df337345924ee1831e105c2844ea78e6a37b66e68b20964b0ecc5904b078e6e0f4256cc217168d2ae66fb881892371ee437483a50ab229dc40c869707023c823bcc271070d088e1d282230ca60c62388c1871e091c2602b8088847f2af411f87110e121aa450b89eb0ce21374135881d0c6a26b459787588e130bac1e18abd07223a3448d83d10e6a1cdc6e687090f721de40ea83a702ae2ae41c383170c8e09a410c86950a8a14a40f7809d135a0a140fc80cd13711de639b86e912e51c46075823f05c22af41c889f90ef2285c52589ad13d609ac58386f50e222b643378ee0960f1c245708a6c8ef303ac11f82e1160e0f142bd8abd0d5203243bc8b24960f08fc583497393d62bcc4bb423f81d608fc6f68b2f01d62af46f6891b05d62b041e189730d52137450b89ad14e619c431a8b09068e1be41168713058125ce48d83a507220f4439a87371b9a1ee453b897315723be4753497392e62532790c09d0c42377a11fc0eb047e0bdc15d80eb01ca2cbc25b8c190946299a78fce3f1bc908fe11f83c50af61de478f423f96360f142bd823f1e3f03ac55e82e316493c361e280cb1e413b3e1118653063937b61d282eb1d9d1c366f686f88d930404364870c9ca339441e5497392762c244b94f03897e1e9a77cc5290aaa07e44d14ee9877207e2770c3b5019a07cc15c832f065235c2765c559073a3b2c0ef433b85720db419d4edd8442056c18e4ed79cb2391c5884c339866400c6a04ed384320c5a584c0cd07722c22767c3c303ae0d140c483870c5e09bc03080e29d9737dc6eb4ec98e16) (ReplayFast.packedGroup 6 0x3d9647086271171358e3408f651ac5438e81f8f65811e3cce1d082de86630cc41d08d638d023d926b0c55b09c2355e29b858a92e725cc5fac8dd094e23824b9c4ab09522982142c28511cd0cc6340867f0c2a17642e985d712e60cc404745cd925a241405588f286630b6c863833121ce2fd487185cd125634c421f8b8a97eb438c48945cda1c6086c4824331a18e0b6c83f81110b262fd42e683311aae0d7c49689051256086c2538c949aaf289428f891286630cc451845cd9b1617346d24bf5a0fe164c86380771e66358c64c8d571ac217366cc85cd17e935866b082430602356c2c18a30a1cf073411e90e59a3e2e2c5db82431731347e872825b049e347a872cd2b048a354a871cb7b037e334a870c26104b634921eec2db07b935866d182431ac1355e6c582431aad358e6d28d3d0486358a83fc117011d3bee33b87ac9793133c77d4bc3802a41fa1eec3a107b92da65b481bf087e363a5b4cbc31776109c0dc8bc91dce2da2863d0c70e0d34de69b84271a65437e2ad8dd0a1bb130c86dc66503ed2446559866512210f361a783cca1b340f444d50d78a9a228a86ac0d71f55434e1ca81de9ee708e411b85a51ee54346112822700121694713501d8e7e0d8a7a2c55f20392cde1db8b3694f30e9c53c4a7f8ab629fa481c3a11205293e1ca8f4482730f9c09c46e3809e1b8a331c05f0cc5247e8688a4f0a36247a868c51f0a32248a854c38f2151433e1cd8694a19b064476d40c78026002406350a99d0a0782710c14d1c4137de6fb8e589dd30ecc4884e718dd2206404e83a5054a0e0453b4dcb94ee20641c08dca9bbb0ecc7384bd1819a3ba25c4cbd10b0903de2b486e70dd237343c181f901ee1612446d0a9111903fe5c48ddd169e03fc60c4bb1975e10a45d84d899b1210ac6c84b35966a101a865c38f1ca9432629e853309c92fee3138bfaa18f0dec1b983188187006c00680c29d8b11fc5f1412d825a05aa58cc3a505423b141524097812e0e1a581c3a71631236e0eb8b02911b236c4464b479cd20f4a126c24d168d43161c781e0a153147c28c888e9c4313147104d438a92151c46f4b979c72101435d85e106392e4e5d2824f1a8522ce45988d2966b011459a4b399106146c4564265874e058401f81e681f303e459c424d84ca2e5c126826317252e5e1328b9704922ed2840c3a715b20c6c18c82111cd13e8e11e85029e9b15a436581f49c430bb47a64ddd971203cc07b8b769aa33e8c6484d4596360f14773820296670e945994d298bba101207dc0fb1a522f8c0768b769a5303c407a8b4a9a3b0174608c03701112f4671081f681f730645e880fb169d2e266089081197d2e1e1758ddc97072e245cf8b87048e097c5c14b9f9712099c1288b82970f2e1c1298d1897132e245cf824304b62e0a5cfcd51048a2ed25c4cd291a3a093c5c44b35874a00fc0218b3481f32e7c5f180f916ed2e7e07e80ff16952ce665f8b3916dd2d1e5a38d411a8a099c5c84b47968e2e9c1288b9e968f094c1278d6a9363090c64748b3917a0b2445a48b1916222ca45dc3a703aa37cc5a3838685670acc1578cb0916722cc4d882d5117522c616c88b0a0db0e448368f5ea12b1ee472c50878ad20ecc839c5851c4207e27dcc3b51f7122c616682d3116140965cf81bb18c9236e28d88da9653004c59448b3859e0b1c4594fbf8abe2a5a797c5530cca2bea794c015001205c215ac3b903a60ad2326c64d210d39de5408deb0df5385616d8e149a2f05740e7433186be24da15acdcd0e421ca40f982b5066123e6812862a8c8b23e43224b2f876e3efa55fc55f157d2c7e2af81ec81bf42a406f85be8a170c1c1c340338066142a4d4ce7720e5142e07580e5165e03ac2854285850a24961d18f6491f326a447c4033850a15ec43f83c504063c8c0ea8925163e0e9c0ab8ffb1be6024c3888033039d2c7e142881d01920f142bd8b1f1e5e080c1839095071208fc0ba86591a2e3ca284ac1d5070e187c4974925847e0a1458f8f2f1a2e249465c506584d61caa58fc0eb163e0b8a82bc0bd02aa079a19fc3c5047e408c0d34307867e0c1a794ca4b14ba28c41d79094963f42ac1424727845e0cde15e8727066d0a161428b1f1a2e3ca23bec00b0ef93a66005800901c13a468448fe08a1712d474c8c1881bf142c00f80de945704fc5154b1f81d60b8c142c28507423d92183c12f0c810a164f59057163e0c1c4bb808d050a086c51843078192207482b8307011a0f142bd81d71e461e2c101827303020eac74846418c820bd27e9c3b71fa5415e075897385be023a183c08d126e28c41af906512ee24dc51889eb12e642ec1ce830701461bb41b69056964708dc5918065038924ee0e881d31275430e1c8834f154e378e6f18e7294f7157c1d480bd14f543060668102a17f0e847c4496f827a25ba85ece2d20d142ee10d89eaa1730b9c82a50b787160c2a85ac38b071a26fa859c3910d2d42c623b8a6085570aac1984fbf8dee1c947df50af84d60e4c35e4f2f87463cba7dfc2e706a63efa856c3970d31168e1a9830a85731bd437c86bd0e260b942d182b8a1570e8c81f507da0fa27aa794c0eb096a3a6465f4de59e522c82596c34f16590c161828de4a12b0d3c84a5055872a41542a950a9803a005c06f50a78036005407150a58cde3ae2851c6710d4d)))) (q (q (ReplayFast.packedGroup 6 0x117c04181dd0b6e16a4008801f0c5603044348d1d1a5d34de2db85b10b5216ec5a44d338f9e023441b4d2f87de34bc698c47d19c134be1f78bde9a5b21dc28688709a3f12744344b0b8dd21ee458584c29a3b11e423b8ab889ab1ba43dc84c309aa375a0aec3ef07ea156c0ae84e30c8e04d4765415d87de0fd40ae4c858ae637a255ccab907ed31ce26784d11d95313e1f78ce88e9317ac21e87489823304463984f919e5304627b84f518ed2fe65fc8c4f099e315a5fcc4d309a233925fbc48b18412ee65dc8cf7086233aa5dcc443085a33b25d7c39d1bde0fda5cdc44d1e252e3e2268e388f9b01643e64b8d88a2045c68e46bf83721afa5b4c45b09652d9e0de852287f71724267847707f5299602d8c108ecf178486f475f96522caa15ac3b307160b9c1e582b50e691d2e1d985691ca91d1e06784a5210d1d0e39b86e90f7205cc6eb4719878a412a372c3bf1cb91b0e2ba83bd04051a461d289328c53139c25f862909c214bc7de462980b200d43a145c19c72325229ec42309e701c42fd861688e3400c1278243171d0f7614b8a86866706dc27b8522807b0a5c01e43318ece13ea185c3b520c90a1622d8616843b17dc73e41e38d0233620e0cc91194a09145b84031806208220b3c3c50405059671f8dbc80e301c430a816502ce29441aa8d6282cf059410e86810cfe17642eb80710cde059c1b083550382078c289828512621d7c49b42858bb201c410e866f02ca059c1aa81c11e9219c452241e394de3d2449a41c18a1e19c4524416782ce143c52d416794b23d244938359147619dc28b8a5a82cb059c340867f0ba6175c30a85d900e22da410e865914a205945318b9b1ac61444495902712d20ebc25e855107220c7409a84cf1b4629840e8862708e211fc4ed81e304461b9c17287210ee613cc19a41678cfe1a0430a85d70bf6059c69e8bf882cf363c213843f175d05962eb821d02ce19fc2ec831d02ca3d242648615026a0bdc2e081c11b1a34b41428427087e36541858bb8850b00c41c8896906861d2c33884c30d8628f43748209075e1cdc16983ca8383175c10e81670cfe176418e81651e921a042e98615026a2e34142868f1a7a2e6c49589690ce228f40bd8c85038208f468f428587220c7409a833112d20a148488deb09850a161428a3d0cee2992198c427087e365c5dd830b80ba022a142c671147a145c48e421d80e20874510833106160a12198c3550ce2286a185c5d70c2a087451286810ba62e3469e8437084e10fc6d286e5144d0a1630a821d1a5e289210ec6810cfe18542ec85d30bae01c42e08659072e0f74528835b043a298c3248d8d1a5a13445cd86710cde28f41d782e706161c643908741066613dc1228d951e220cc210ec35b072e196426484e7026a0a146c68d2d1b4e0874355834317361d1c3388e0b147a149c173817b061640543a042859a6218a4348868f050a2e6c27381350a7a14542b2892b02b225a48158dbc8c530d6c6d286ab0a7b1d7c53343dd8d0219fc30a85d90ba6175c03883dd09ce34dc29e8d3116ce362c6958437084e10fc10d8d991b262edc4e9805d0c5200d46b04b678d0217642e985d70c2a34c42fd868f17ee1a0433f807106a20c0451d867716cd34c65c683011a661a3c698453d8a7a362e1a88a3b0cee296c289875f14b914f629e8a569a6f19fc2eb835b17f21a042e986150bae0d6c2fd8d3d1a6d35860448117054534f62e986150bae17ec3478d8b084e10fc6c9841d176d34de6c78da517ef109c21f8bf696cf175c2e985d91a6634dc69e843f1e222d9a697c5d70cfe2fe66c68427087e19fc30a85fb1b2a10745dc4bf78d1e2ebe5dd841d1b2d2da65c68d8c87bb1a0433f85d30bae01c41ee8a5914d20d6c29e8b69171b363c3478d8a96d319fc2e985d70a7a1a0421b8427087e1b946c98bb70cde3c42372c68f08fe2eec6ce8d970c522fe229ecda31b1a10dc213843f08fe366c6ca8bb90c522fda1eec3dd07f2143c37243dd8c923634287835b06a2296c33b8a3a86ef42ec5184331975e133c5dc415d8ab61382038c5d30bb21a04198807102ba0ddc7da83dd0a3241f21bbc6810c2a01c40ae851906ed0576340867f0c2a1764198807114c2189c4ed83a1218e3e245128a3d0c920d4466a40718662175c2e985d90c2a19fc340815d00e20f7487383dd0a7a41f40fd8d608a7b0f7429e862714c2144c372c66f14d514f64ed85130dc90a1621b90b080e314f4273813500e23d24544875f050a152c5b48a2512d20e5c0ef86eb0dd21c743c18973171a16142b28b9b8cde29925c6c3970d1e19c47ef8a3c96d301c43af8285039a3b9c11e8b6916ce12e44b98b9504862eca5b4c43f0866361c12d8d2e96cf2e3c3478b8c80e319bc038907f16ce24d42898fb096cf2da43478b8d1772090c0dc8b9b047a2d9a83fc92b14ca14547d8c75f0509358e3388a3c80e301c4039806f11b901c64498071125514f65318fb1050a144c3378a6e82bb0cc42eb85d90c2a16ac2d4867f0d0214f40ae83779f620a120aed07f02ba0ddc2c98a708a7b0cc42eb85d90c2a16ac2d4867f0d02358c0ae837714c6147e28f893086ef139c01a808b002a023c08890c702d20e8c58f415d80ee023c16d810b0222439c273815d0a7a026c1be837707bd14f629e853309c1439e4f3862714d1) (q (ReplayFast.packedGroup 6 0x15dc34f4dd386c208ea6d3d0d51cc136962ae8ffe805b00b41a14da3812600ec0084d9d840a366e1b981ec94eb19c453a4d9980c6106a31fc61b0c0616fa26cc63f09b2195a07accfd184203d45bf4d978ce21a2a003c4c3000e20626cac5711e0d1e7e3cf8f929b27025423640118022374a5a3c011168d363e0089080966700445994ad980222b6268bc0111a2d22ee00888ba9b1b0044734464d802219326c5c01120e91c46008871094fb004453e4675802219d26c4c011208135b60088e1e9ac700447ee4ad380222b4a331c0110cc535860088e809a6f004473c45bf802216fa012c011004934ce2bb866f0d3d34b60868708971334b45c48b749a5b10fc2198cda99ab00e42034cb38e7e30761a79090976b27043138a26976317fc15d4ba9a15e1cda583c03500b2070c04343d5894a0f5207bc3b3071e15340f086e901ee2c1a5b6c35d04752bde03886168f8b004405b87c4835f31c45b881af18992bbe0068eb4959b12845304aa385b20d8a4d9c2d70df5245e2528e5490ff0e2c1ae83ce90ef15cc34f42b381960acc662401f82ee2b9a008c01f002221fa435c86b1a4a34ac1308b8a90d721ac5db82571ad921ae8708255175121a67cf824504be357a00cc0191941217e22d80888d430efc3504859894a161242bc47908ee2f9a426c3b107a1211e1d08fa0907f33747628cf88fdf0e6414081e087b70e8c1ed423b9dd2373c40f4011802208ec3f7851510ed20de3558746905315341c7874a9047152c1c8874a8997132c0644809877e2022409c3af0f0d20263578fe882cf0cfc0b348038d563d7a400c49d0b091fee1e290228fef15343bf47f381a241a23eac3c30ce240dc79a47cf9cc211a406b849d1f551f2e1dc90c083130f040c48f5a8eb3195457b46db8c6e03221f8c3f11b122ed22ddc2c90b6f09ac06b87588b63033c60e45a9896a33e22a7c177188510ae1cf8fda87fb0f1481943f585d60f0c48b43f1976210d42208d8687df10ac5bc42f987223f62115c3970db62a9a05fc083039d008e1c88f8e80332e041228cb68023153c42b87cb05ee007c2d885a9003200442dd83ef07ea34dc11580bf05f21aa401188031e8a21ac32b864919aa327412182a919650be600f85b707e20fbc01987cf0106023c23182db1546208c83e821b193102fe1df86af07be0e8441487cb1a6e1abc1df8fe907be0e843f987f7011e16a400882f70456086c2c18c95017e1f54041811507fa0be443440bf81d6028c05f8bd88fef1abc1df8fe910111fce2d4801105ee08ac0118ca104361fca3fad0690eb61b9a3e5c7cb004620243e587fb1bc220fa0e0cb6d03811f2e2a786a90f951fc63138acc8f97215c7cc883e8a9f007c2db85b10b5216ec3e587f10a9d1f2e41f801f0b6e16c42d485bb0f961fc43fb47cb803e16dc2d885a90b761f2c3f8c6ab16911f2e1c880230f960d6c848881f0fea3a343f847ff8f722a9a3fbc3910a9e1f2c3fb823b07de0fd47a28d2c8fef007c41b835b2122207c4238e8d10251f2e2a7801f07de0fd439b87b90fee1f2c41b8f45154e21aa3e5c7f70e6e1ee411d83f50a963d7c32387a71a59153e11d8023003e0fbc2a788031002152c3e587370f723d7c323850d15ee1ffa3e5c3911099153e11d83f51366153c6b086470022409c2d482291232055c2a588590ace1f2a42cc3911a661e223e5c3ef0b0a2fe43e584a910bd153e17b801f15de153c42c4d618722152c7af87c31a671cfc426c84d10e30d54848484d909a16c400c82a910bb0f0c7f2454f9a6614d6041900e89e305d46dd44cb8d022c6a1f0c4ad0f61007e6b088690ab621c429a8809073a0744577885d07e200441f7801f07c21aa42c984ad0faa0304052870317c22f7c37884cb0a9e13c411d88769ac315cc2c786a907c114d60ea85349a7b195c3464d3795de2172697c5710a0931ce2ba8bb98aba163a577cbb915de34dc69e83f11a5e31ca69ec3ef084e34f269bc5b10b520a12642c52f07a531ce1f883ef19b508ee2bb823a95df0fbc57784331713109c5b94aef87e22dd41f783f1087e336a573c569076e2e22545c5670ee51fee29783e10b6e16c42d485bb0fee157c5a488710a1a08ec43b47f7804620221f9c4891a210f8601183e107e6202429ac55d19090fce2db85a900220fbc00f81d515ce1fdc54584ad01821fec3158a9d08fe2bba1f0c3f107de14d41f083f317730fc46398bb887e70fcc1fa8587189f16242a143e187c20fc42138cf487c30f841f883ef189d008e01183f107de31cc69b8cdb1a7b10c466f4d378046109c01183f118e634be21e8cec98e7108c2d885a90c2d313e2168cda961737dc54048639a3e193a0aec20d041e1af2011cc4f18e621c40ae802289ab0bac53b4023804634da11dc3f107ea08ea011c4d5189e008c3c186e90f72206423f83f68047008c2ac83d489ab008c2ac84d50b0a158c43144d5989e0fbc3c184d51616217a431c3f107ea16142b2823b10c5313e01183e10ab20fbc6278b0b0f060f5469b4d1f814a3e72627c8710046156462785670b0a1e0c37487b90986134c6eb4c4f804634dc1f0c3e1189e0fbc2c3858915ce37a268ec13509850f861f78cdc8047008c42e416b873e0f82011cd1f1a5e34dc0ee8023002205740b583ef10d221c43f78d1d1cd934be24c83ef07e2) (ReplayFast.packedGroup 6 0x6ec62c474d84ce2dfa1eeccd704ba327c54d8d0d08463c5c688860b08ae0f745438ac519fa2fac13a879308fa1e64742460b8c1e108c673860b19e611742f681171f6a32d478b8d1119ae097464f8a9b1a1a2b143c987911c221d341a6805318b21f3463b460b8c1632d47dac25119ad182e3058efe8cd719ac17983489f4f1554234852c8a7b1a1c29e868c9b3708040ff852f1b353e460068009034d3dbe2fc8e4c9cfb15dc73e4f49871e1cd439b8dcd0dd236ec0d981de97b712945ed4b6d87162db2566c49d15993afe1cf903e8fab1abc3ea4e858b863b421fdc43707f539f60c8909e95ab15a456a47cd806a1f326edc5791cf917461dd8e4480631744018495f8202257a53ac6ad14e90b062ec82c086cb0ed46ed4231841608c2192c3b5064904c682d813086770ed419d433986ca0ce209cc02f02710c161ca8304966b34a459a4b47874e2d1a6a2c38b208d33161ce900c95c30e6c5704c8d8af63512582c3bf0d5e408a008cebf00223c8a295ce9b2041130626084e28a530ec4294852b092a3e443b183671609303e7a48a870eb10ace57e8780842f1ef438e8e02842b085410b83bf070d0ac61598cc5183e0ac460749b1842608447b789b104aa09246464e19843620ea596c3b3165a2bea701c34f05ce42da078c38f076615a441483d101e238620b2c38f02c92f6e16580d10fed1f863f088148e070e54381470d8ffa033438648738042214a424c38f0aae077a36dc39d0d560d541e74021804215c4356866f0db50c5e356902280431ab42b9880517b6008435285b90b6618da010c3c700421ab42b98ff306e6084410b8317026a130c3738dcd1092205457d887297b716cc35680c90b7218da5ecc3a5054d09fe40783d084fb09f413f8be68503152c407427f85022f6413f8bda9bfb1ffc1b48dfc9007152c4014c5785920f2a436d06b079d217e1c78e8520bd04762b4854d079e42a439a873d013a37343bd81f90b0a032c24c811c9087152c836480f8e7a1dec1ea47fd8ad22f423f3c8250faf189c432454f8d663ed2142c021050a16cc2d58213001e005c108885f02ce022c7014167895a3a3a010cf8d050a16ac00780210b7a05a476586570fae20ec0b38141027a1ff20b3c0170042315c32486ad14ea059c0d088430a9e203a070c0e101f51f5e14287d70fcd1b6e2dc85b30db5217e1428213001e005c10880850381059e00b80210aea059a36dc6370d3d0a167f182850d52164c36d80eb0b56003c00b85bd0ab621b432b81cf10be1a32762c21304220702701c61717050a1635685930b6616ac1098211194232dc12382451a120a145c043019942336417f83008db71f4436d85b30b56084c1088ec50106185c73781171c053b162d985ab042608445c18617095a380e747885290db003c010855b0aba05c236dce030db620543568fa70aea2ee453f883b100a212443682e7069e424a36dc5b90b661aa436d88149c073f6c1c88e031fba207a701c6a91d8a29d441d857310923e4c173834f1c0621b27edcfdb1fbb0d6c41d4fdb8e6e1ba47ed86a91d8a20ec2b985531f2621b27edc6ad19b13f660ac81c89d97156c7f14ec58d52369440247e18fa2033441747dd8d5a1fea3edc2e71c050c061808eca8faf1f6c3eb87e10c92427476286a914ea1f723b8c1910ee13f5e1ca908a9f5711342814fa18aee42927c7c1c31d4526c64d88f6e84fb0a0464c827d19850a061418281191d3dbe1098211192232941208cb89363084c10889b119453d1617390a09d8b0d3c85c4e77894a224a734c57d1ede24b2009c013001203020a4c14903ed38ae3ac8e391e91387e00980091e8938062ab80a5215137be2a8872e9bd30ec41648e7690170ecc1688e2b17a11db651d86ab0eda292a3fac7f50e051db64c8876d149215b435685730202257c0e88f931016291437e8e0114851db635685730202257c3378de91fc6164c73485310dd2140c2838a430c9e019c70f8ef48e772bf437346d98a961d1a191c54b07a904067d08101064624747fd8a1b2042291455387c10ef63e34525854b0ace3b142c243239f4204044048a3b064629145818a1b0db20ea44e58def1f421cdc3dc8e5914851b660808323163e2912191cf8d0a36292a084c54909521d2a080c9fb101228ec08082d10592233c05d89ca8203290c08088cf064626447c68a4b1e460424083849d197d0406521880914760ec41918991013a3e3452584a91e46032c08086d90e761aac3b648378a920ecc35586271cd90c8e4048a3b1f1e290c41b88cf0176272c31383229f1f3e34525880914763e3c3558a4313963eac7d8d0950f053eae7c68a4b0a9215a44004fa19f1a292c4048f9d8d5628ea7c7ca97119e290c41bcf8d14961524404883714753e363568da49e8b15d438880dd04013cd63138d0e924b1aa4492401181b6004273cc3a30aba3e3473c83d29dcf081482d8a7c9d8b12745214eb5877a401a740c54b0b0939f626281950a0d39e63618da3151939b61c88fd707a10c8e2a2855d1496290c24e85670d560e441914e699486164c24c875d0dea202c4c883c51e460324065863508d212542b590231491202e73089fa8d4715cc35883bf0d451386272880b09c13976337868a8fff0e2c1ae83cf0ffe1cda70fc4ad119d37de6e68dba9bdf21fc1d889fa9bd3))) (q (q (ReplayFast.packedGroup 6 0x18dc1f280c9104a14ec2bb80e9042a0e7c76281171c3230320dac6a9036a3694439421f90ae2f7a0dac5b90b6616ac2de81b51691087641f88571a61082e1098211155907f610982110415078e108821303fa11c40f1420b994234241238cb683fb21a47cf8d2104a634ea0dac6ab10a504e6355882281eb05dc1ab8e5081bf15a440540ad815a0e441ce885302722012056c0f510f602b44298f8d004102b607a887b015a0e7c14240ad8b7216cc2d585bd042a075c1bf80df0fc202b207ac0f510a61f442dc85ab0c56219409c8805210a029454e8be7042a1f5c1d08824827307541d1821481eb152c3e882c50d5609fc079c3b1105d038e1d0900a815b2adc6f940978a961aac7364075897e3ae477d850480d72a1c02084e680d31eb47d140619f9e404c34f405784422b62029c341067a0e1a023c053008e32aa029ce0f16ee093c667404780d2392a017c125009a1ad2016cc85040500a60148d0700ae00b402980291a0e00bc65a82530c162dfa017c02d0052341c66b83dd0e9900b60148d07005a095c5bf402d8052341c016820b193d00b60238cf3005e32d40148d07005a015e2448cc6805b299401b821f0059011e0fe802f80523ed4683402d822e08a2014c029196a00b464f824319ad00b60238b7f1c1e33cc7c1821100c200a465a805319ce00bc62c8f7100d6344c27585090b9e133c10e805902521f343a78d631c2200b2017c0570bf234440238b7f1c1e33cc01b802f00ea116c6968708805f015c2fc8d11008e2dfc7078cf300c2014c67384d1005232d42fb8f3b18ee335c02c81351f060b041d280371a260c6c2e782ed05d62b647c284eb005e06ac247808901b6308202bce4d00ae011c5bf8e0f19e63e0c1088061005232d40298ce719ae00bc2758509043a1d3c3a88e111c16025c62c8f7102521f346898d630b9e133c016c02d17d5025e2688b66805f335c02b804716fe116c67e8029196a383c67985f71f060b041d2806100a6339c0358c59005e13440de86bf18ee01d468984e706362f2417682eb034e020c25288e280eb335c0de8cfd005232d403a8249198d01d60298ce709a200bc0238b7f00c200f454d88571e5a160c3418d1480d7335c0148cb5008e2dfc7078cf30bee3e0c16083a500c2014c6738f711a26133c35f8c770b962a8478488da80af011c5bf845b19fa383c679805717ed01860238b7f00a6339c21184271dca33ca023c04719ad012602f80971351011e5c680298052327c7a58aaf16fd00a60148f4b16fe011c66380f31e163082023c0291e962dfc785803d184203b45f5402980c201247a58b7f00a6339c0148c59005e17fc7858c21008e01ac3678e0b19ae096c64f8e4d0846113c67984d10666123c63b8fd51a2101ae0298ce7087e01d2030cf4b19ae2dfc57f802918b2014c6738f4b16fe33f421d806119ae096c64f8049005e3c2c01e8c2117d6011c048847900ea1b3470886d107fe02b42cd813880c33c2c07a40499e962dfc3c8802980523d2c5bf402980d633f40298ce700da00a421d8f5518ee01245578c9f1c963dc466b80611a2606d407a85cf00ea1b3470883ff08ee11e4686832b17d501ae03585ff0482113c071424180d613ac3ce85ff01c73a54608406b80d6413c679406b9e962dfc66b85ff081e3c2c7258e950472308463b9031036a0734284890b01ae23da029c06b16fe014c68380e31e9632d2071c0531a0e01ac5bf80e3198e3a1444840e38492335a029c0e30f321b8c211824119e617b41f98c7700a61d4c3cb8ef087e701ac5bf86e308ae33f41208cf300b23ed465a82a90c0a0fca120c06b16fe18642268240971f019c71e406b84ae341c66b806b18ee3d545c6c24f196901ae12b8d07155e327c66b81bf00da05d40e6824f196a392c030806b15ff09846634aaf84b6335a3ccc4df1a251c262478c208dc7183c120c0e301ce1a22071c0e316fe0904683825784ce335a114cbf719f9038e0718c9f0482341c105c25d19ad07f67148cb481c71c2466382411a0e038c218844319e62e3467e40e381c62e3c67940e38e12331c54d8d0d0bca2bfc5f580e3007208a413a82411a0e07f467e8cd70bda170c30887930f323b442458d1118423ddc1288cb483fb090468385ed0bca1c246638aff17d600e462c8457022e34b45328089184232d402c820b0dc631da071c47d04ad025e07181fd012d1c261208d070913098c66b425799fa115c71c42418912331c1208cf30c322dfc7b1870884831224663824119fa11545428e3916fe095c64f424184822fda244c2411842175c2448b7f0c3211647718f369123308430c8cf30bae116455744898482122461085d71122115477187c91e6f34442478cf29123308467e848b1e6d12261208c21112231dc0338cf30912175c22a8aaf9dc6123c688489198b206ec120806d02ea071c0358c9f1122091465a4891984217fc0348aaf19e612262458cfc80d700240368c21007a2fac0768f5300d6142460885ff11222abc08d42418482015c0308b7f1fb632d2120c241193e392c65a848916fe3f6e1278cd68e13092c65a4489808a1164384861919e611642eb84891dc63442120c2411e1632d2120c241198e3a141228b7e9e6f38f46794e8580ae042c79b4ac580722b12244c489091e33f40868c20958b017422680888f23) (ReplayFast.packedGroup 6 0x99633784bf0d92140a104ca950412152c1f683eb05fe074c2b487730b661cd437a82650fc61fa46dd8afb09f21f7c338802885ff1f6428a881084cb1454428883506ba18b2104c54b1f4205d42b388170c7e0ecc42a4005878a003a001c00310ce21bc7118a892042027442a854b0d56121c31388268007000c0024147807e3a2a002c80910a9000e2a586ab000604d40ab883d07ce0fb43248aa71cea135a001c8670d560e442868519099206b42a583e7000a000c1f682090f6e1ef43df87c30eca1d5c39f848309ae09940a3859919ca15fc7b58c9d05fe09641b145998b32178420684050102073a2ccc54b07ce0fb41f58ae50ee6072443a85690316205a132c5a107ce167c2cc86dd0dbe1e943c9865f0c2200a42bf863d04ca19f467442658bc2103413286568aff0f9c1f48cf119ca16fc68244838a32152c1f383ed07d20fac323864909a62fe45658c510ee615fc2418c53013a11247fd883284131324001859f0b320fa472c8695154e191c2698bf918a23dac62482090dfe1e4c3088c550b7f112c72744d9869e16aa0f4c1571c423fec15b818f00ee071a0b1c51b10dd02562bc8a95097e157c0ea81631ba20f4c27181e90ca20dcc20184d90406025410841638af212fc0a981630f222b441088025082e16fa3c8c579097e157c0ea82011b3a3bb4108478f87523eda3bac15703911d5672c82c91bc50546262819502a23c623a9c77b0645121e1f383eb090e42ca3a8c3a903cd1d360c1818d056d1c266cd853981ba036c012421f9bda1e020ffc3390782157c0ff8205032614e415b821f0d9d0ce606e9030866b0ce419a42ed8af60bb2367c20b1db10bb61d183bd05d91b362108cf48d6b17b443e464d82ea3b022f6c6b50d9e193438485ed077e40648058835074221847cd88208bdb1b34367864d0bda143c80c8a7510663cbc42046cd8d9a1b3c2f6874d101a2a342c987b3021e12ca3a6c50f0c9b1d343268ecb109d1d36437857316991c4671684908e13193458288548dc71acc5dc46d18986156479346cf8c9a2152366c64d0d662152364cf231ef63232360c5711d711936356864c8833106420d85a500121022326c64d0ab63ffa326c5ed10b621bc35685930932193428788748c9b1ab42b98ff310960ebc3ee88170c9a20c235fcead0a0a19cc759469f9d8204c45948e528cc70e3c1ae87771565193606b864c8bef1a7c10145ed8f6217b424c85f710ce198c35acf8d100d1a7e2ae83a91b8a0cf41e9467585d63dd22f9c2eb158117b62f685f70be5121e3df8757090d17b62f985ed0932215443383e707d6205c33a855710c519d616088068cc70f9c1f58f050aae347a326c3e907d615bc71781f88bef12b43e945ed90ce1ec425684990ade15540e983ed07d617dc2f6463f83a60fb41f5852d0dfa07da316c391103d18661688f3c8bdb074c1f383ed07d615543b987550906027442a8e090bd9182e09a81ce8bef14b41d986fd16421f4a2f9ce8f10a917c604181ca8bdb17b42ac85550ff117b60e983ed07d61dd436383e907d6124c06787d28b7f15e47de452981a2033c4c1436781a20ec425285670a5239541ea83671fce1e022decda1179e093c6af45b99566410c7a245b387d60fb439745ab87222c3c7af459b80c61e3a10fc2b71e56026a10ec21d043d16460a582b680ab015421385f31d7a17c2246ce3f03c1037e35580de89130ec41688e5488f3029c13582cb0d922b82238cb1b078641ec577444d804a05a40b780b5163d10ee0208a9287ff0ea40f643f38aa20f761a883d985ce1b021ebc6af0d410d0635688768283320427a8c88802300440a088ef028a24a20a0c13d0282259a008c951121e04fc511400f801e004219ec00f1b450cce0078e1e8657003c31f42ed801e3b9a160c00f1cf10ade00787c4850b003c5a34283801e345a13fc00f1b19095e007864c8483003c6c54229801e1c42110c00f14f9084e00786748423003c6c4420b801e35b20fec00f1ac5078e0078ad281e7003c33140e9801e16fa012c00f004902b61e18238801f003c4d84021836606f463e401d8cde2c6a00bc55d1d5d003e00b800f04160082007c017001e16e42d9863701d2078c3504017815a003c16d85ab0b7218b4412882f0b6618dc0748211022e042c0888017003a07f4079848d1b720a0c69f41fd815a003c16d80210fce009a079cc410506309a010c021001d007605681110216003c074801d17aa2a64010c3d907ae37ca00ec5b90b6602b40078637105e0b6c41285ab0c5a045c0858111002e03a406b848d102a300455883bd07b237ca00bc2130422325400b828317a62ff415b8bee802f36dc6ad82b71879003e42980e9058a003c00b801d004208a443d85670a9607f434182211b1e20ec1ad80f2844320142d585b303fa185c114887b0a960884429839101d202b41628f231d8a205404183b30fd63d241e841fd845221ec42980e9015a0b14109821103fa045c1208b4083fb152c2b3821304222e7c079c3630e7a1dec40088648043214c07480ad0b7216cc2d585bd03fa185c0798b49004215cc2ae84ad0b2103ce42980e901e60e4416285670a963954120c49d10c908a642980ad00423f2416e4221815a084c108810b038108563568d0e836b0e2c59640e98d5202b42dc85b3002e084400e81b505b6)) (q (ReplayFast.packedGroup 6 0x119c30a80e9065609c46ef462f96363dec3174811852e3252406c2d11219201e30e809908d9067e1e186790752075482c8b871eb609bc0cf8197004920162548a568fff43343fcce290ee11fb6454851911591fae45388d31196127457342858a121f9420b828507fd1fa646a8aa711891f9e36b83fe8fc71f8c55f47e58a623d3a3f1cfd11e051f8629883fe8fbf0e0457446698cd216f233dc2eb0cf62cca380c40d1ed6175c2ee87008fb32b1c59a431b8cfa0c6a3ebc22316651f4605a87d081d3184c30a80e88fa70bd43bc47d1817a08423e2c53301351ea651387ff14d11e9600d84c518751e761aa822f1a951e661c58c1c8e23063c38846d7816a1b5a3c9c18f0a0a01740e34791875214c426283ff07a602f40b7421f8ad2087c2c2478d86fa416c6b0477385a2260a3b2c64913411cc628c89928e23061401246e5a0b21b92379cd61070d1b960ab8e211ff602d4012818f03911b7e05a809b0a660ffa142c0b50509024e3669035031614246ed8ead00c614c4012809307fd1b2e2b486cb0ff91b7600a800902dd12361c7848c8daf02f40124489896a033c0528be31a463062165c789071632ca07ac8e501ea122450a82cb13d1122624480f507420b147d746d187220c0c40f402d8302052c016448981ea239450a82d114b50af611782bc88f300e40e741ed8d0e13cc34640f581ea23944ba8a1514d60294741864e81eb3e3407a83c708f103d65398a5b01ea07b4472857b0f161b441d884888d9b0ea482b41ed91ca0e4435581ed0d991b4635583910d9b0a041e8465f8cbe0bd2364c54b1f62161235cc6e91b951ade3798e60867708bc15e833b0c6a196435046b58cca40e2334c26717390a461488295070d11e64728a7314b6285453584a908f226ac38680a5101225d223cc8e514e6285423c866913d111e62548f0d08f119a61de8fc28cbf16bc2da85998c6e2c6a19ac33503e6196437c8dcd10ee1c4c39a86350b310cd61d9835702ee07cc37c86f71b9a1c4c3928735066903d607a89348c9b02942d9402f874a377a001c003005d001e00180068463000c11845a180061ada242c0030d710c86001878c81eb0c84472810301ea29ac50a848513d107b61d983b112fd03d647280f5072229ac50a8f0507620b443748737079629d41ab8a4881eb23940f68391135628541dc80cd05a229d407a895e83db25d42ba855d07523f1c0f64321926a16841908a5a8c7f3734104432192ea040c1908a6b0ae62bcc472864f0dce37344d5856f17a2398c4fb432186421aa44728975020615d41de8ebf1f2618fc0528a6a8c7f05b43d48631018a2f9c5eb813d1769087610e883e8c7b15bc06787f4864325d408188e5142a1acc31e89ab019a1a8c190857315e603946058177149118f62ba86b31d7e3e4c0b68c5b027a04fc51446198aa2192485645ed9cc227fa2dfc13f21b916ce36b88188b43296c80281028b3f15645594103820629ca244c3af13ed040e47284a502061aac1c888e50a9628542b384888207040c52d45999eae0afa2c1c7830f120c0c80e45818d56296a081ca73020613ec49a857b0dca19648388a1514921c6407e8a2f0dce0b9c1a987211f7115fe37480fd945e293c4ba40f79d4e21fa078c6ab05022c5206fc39101bd03be07b80f101de03f4843410394e626ac49a8a150ad2239453584a9019a0ee403782cf020513ee35790aa8857391c55d42ab8dea1bdc35e872505550fb61178355059a35021f5cb2f1cc50fa62a58e591c1a2002112c2c91bfd01ae1128c3f00d508262ac86e70f6e1fbc1fb41e18a9220020b9c6b31f11058e390870f075e0b341178f86800707840b180030d6a15340e883ed07d60e74104817283c313ec21581e10afe3e840ce83e902c62154011884a8aff13ec35a851510e913ee0b180030d6a15340e883ed07d60e7427d886710ea15943b985638dce1e043db88191f76161227dc1e106621fb2215c73500061ad42a681d107da0fac54541e183c2205a1f4c1e1102e0efc2bd820302c60fa435786cd0dc905ce29687310de21f046eb817310dd078621581e0890f05d47d0442b8d6a15a409a848683c3000c1ce80030d6a15342b483eb07da07440b187310f820fdc00186b50a9a15a41f583ed03a214b437881e102c616cc3c1858508fa10ac1dc882a8857000c35a854d0ad20fac1f681d10a5a1bc40ef863f02ea06cc0e487e487af195421542098ace1ad20b1c56309f61ad442a8b0510ea15941eb865902c6205c326820882c71ad42b283ed07d2058a1ebc6b509f6215458288750aca158c35483e907d620741eb88170c6a2bec2c187108ac71aa400186b50a9a07441f683eb10963fcc11f85630a5a1bf440b8e61106113ee35586b489af19cc33480e8890f000c0e883ed07d61b42241c53904090f9e1c7817d0ada05221f1c4bf1d550cc60c58fa085db0ec430c4209800615640e883ed07d20fac19842078af2084410340038bda000c43e416382fa2bec1f184fa8007201c001820902c61fb2104c54b04121aa4355858110aa0e8c7c487ed07da0fac28a82ed160a204442281d31e2a398a104c54b04120e8c1f3851505da2c14357881115ea3e242b485b3108a1bd473143e787462c1435787e915ea42ac7c485650b661f643ef82ff8dea2bea104c2090fda145443a857b012a) (ReplayFast.packedGroup 6 0xc074802f8cea15e40eb84bf074a0cc47d0866f1e460f1458d85030c06012474d8ec3070200ba074c0e9002300442a680ef071e06140d8c32b13050616008854d101d03a600880030cea15341ea87890e7e1e0c37487810eb6159c252838f0cde06c458d863501d2417c40683d106ce0ebc48340e981d20f441b383af13e90046005854b07aa1e2439f801082872e5c6654011962a253a001c18511b2002c0c290d700220f2418284170882000c3c187890dd21cfc52787990da2220c73e88a48007159c400838b0992108c27588ab0f8e0ecc7eb85230ed2000c069c35b103d000e1d985670e6a1cdc6e686e91b7607e46de80d30286000a220c00b030a228a21ac56708d212742494417882e0c141e484bf0016061486b904908821e0c3c486e90e7e293c3cc84348883159c40088e0882f0c142b383c9097e002c0c290d72092226c3cc873d0ef6200444f43c98016061418288a3213a238a191c0d7210d0c16464818580160c1420b818507920c8c2a683d50f021e0c6e686e90e06293c4ca892120ce39f451943239272033c2b383230f02373424381f48793105c18284a50ace11042a683d50f021e0c3ad86e90e06293c0d88920830b105c182800b0896159c252844d0a9a0f543c087831b9a1d6c37485530792033c8338f4d146a15dc0ba8184889b159c25289611272151c06783d501fe3d343c083b702ea15dc3ad818512b5112e18284170ace1294220854d07aa1e043c1875b0dd2154c52781b112451106005830512c9105e1828a2086570b4442641858cf206147ae4305894a0c142a585670b0a1e2439f835b15450c16182800b065506c679180cb03610cae2a683d50f061ba43c4873f162a0caa182c00b12b106c60c5866f163606162848635081e125a008c00b0afa004486b818511a2231444e84a10ace16143c186e90aa6235486981350f720e5418286950c8e139c25885c0830b00445fa800b0022061486b85690b0a1e046e68dbb0f121cfc3c186e9210e06c436880d7112d06c60ba8899071e36f440f813503620724444418580160044464841721ae159c2c287830f121ba439f8dbd149e1e6409a818511062a3c45241858f321ba42a98185097e412421ac331111506160c288cd03161fe476d4417a1ae226444a85670b0a1e2439f879921b10f264cb89850aa624e2008c4a500220f221f7c5070a06063c77a43c98afa038625b80e501c10e0e7b482a2865f062c2bc86be802315e4132801081d30b4450940118afa12dc005903d07fa03a40b68c530022146428f432b93da3c144a442f38f061e2439f86d0850b1bd46e687350da1092e125828508520fba142cced08822dd2125ccdb19be10d45b9423598ea13ac01481ef8a121eb465580510bea0cbc2ce87af0e0a08d416782e3197d067e1a787da830b0e0c450888f027a231a074c4ab144a298c6df8a511bfa24aa005c3a901d2002c2af8a7b02b207bc05a87111f41012e24e88e0806309c4152400b81d2426c07486e501d219bc1fe800b1dc200c40c286cd0095054e5d98d4f049635a2005c0e907fa002c0a9419b8cae1a220a9c1dd12e6152c3f685690b0a1e0c3c487b90e7e1fa4316895f069e2322074c15301d1065e71c85d7170505be3be870108bd03a6074800b0aee19bc142888c828f0a9415180411ac103a6005819b028e15f425a888d01d205840cf8e25082e016422f84650c2a1032074c1290aee0ea40ea8e430dba05bc3178e250dae00d420a8f5d1cca03a41798310828f051c298819b0752079c0058d430cde05d42bb81dd0a06019c36b81970fd62ce41c88569076605241aa895e86231a74499419b8cde2c6c0cd87d1032a0f142bb83a903aa15f419583c90fc212d440b86031c86112c18886908793002c446432b8fa21d42005c3a90016157c53d8fa102a6056438880b503dd054e7d0866f0aee12fc28180670abe2cc453d83a9028e054c226414787520f4a07fc56920e5021e398899680170ea400580ff031e021a07fc66f00161424018806300ba051c71487e50afa12e41ff80ff094a0a5c13accab16ee091464a41478cde0ea47708031010f061436b81e7030a0ff40aa804b8e22358407286de806319bc2bb87e50a0e13143f3400b8cde15dc1d4857d0656002c25284b1028e00c40f383d318a602f47b6853119ba140c1e48067010e2dda018c577160e1aec66e803100ce3bd47ae8e2480632ddc01482750a0633ac298879100960ffc17b874f067a1bfc07f80311021051e33780290aee1f94283850918ea0ffc26287911c523db436b83f51956337402e832f16ee06dc21f8914801719bc2bb83a9050a390400581e707a602f4298850300ce1b5c0238147104103862948c18808f19bc2bb8503094a011c8448466801715dc33782850252002c7218043033e10347128615082e0164232400b8aee19bc142812907520754317806703421b5c1e1819f102a05bc229800b01c118be3e6845e850b141c1428790865719bc2bb8b1b104618bc3e8819b1dea0caa317c62f0a11208e1d48ec10fa2208c0f347d39dbe1f4c31b48238cde15dc2be8ec10fc212d40cd87d10752075440b84df008620867a98688902f19bc6ed8b1b078a205430a845301d216d4177862b08762b8a40ac467006a35840b7838706230c4434447e18fa20cae3f0850281d3))))) (q (q (q (ReplayFast.packedGroup 6 0x266400f8a368b47000c28a8a5a84131cd410486fa8597159c16581e08b3b241454088f282130b5c1c681088af3004436489d28a37146c4d34563873a15242b1453f8f060f8a215ce590c4e02ac2154003960a000a291c4a911850a2e54080ab05150bee1cd8627150202ac37386ed20ba1ca438582fa8a3f05d486e44fd8ad21f3a25cc1d10dde40a2250c3591c2d125e1d082db1f51124674b81e6890b159c3b081e0882f1e0c3dc83e79cb225ea1f1c56703c103866b080e082c70d540b1437d876e0f9a1b2c6ab10850c4e1ae8dfc80bf0e5402f404b894a012a187c313061d0c8e1d287de856b05bc07a4271878a0d9211ac34f056908761c7886c82930ecc0a44211873a1d0a06cc3af0db502562ad879e80930ec41d989828007000c56680490d5603640248095141a0b346ff4095812a03644d2409581b2025400184a511c1025606c804900061aac7348a0d076208444b68151012a1ea2108c54b141a0ec43378ddb003a15e40eb8fd70a36289c5348675097e3e8432a80e91486140c1ab8023082a125c85487370c6e14cc04e86e90c3e36f409a84e7080614e404d8024827b12742508a4c826f04f486e40d9893a000a024c0030023127452b400380221aac50180110d56000c00886a90aee19bc4cd804914ad004600880d90ad204dc2a585850f121cfc48683610c5904de06c80110a960c8a06cc003134a000c4c180d90021013e1d8821c805f09bc138846c8023280c0018a570ace15242c287811b9a39844cd400f877200ba001c4ab00060044007854b1212159c2c287890e7e008c4f983e30a362822007c003002224b42b3854b0b0a1e2439f84b68007000c008800f009e15242b388010f021e243ad873f04221b24242404f86fa23f2007c0030022013c0078391026d08761648627012d003e2a4856710021e043c4875b0e7e084425889010f322c5447f81511109000e008804f00060ea405d81e7207a05440eb83c51d823c8c007801d032a010402186610fa608d42d6810f0c56087206cc3b10a92159c1c882cd1ca9013e02780d9082e15242b388010f021e0c3c4875b0dd21cfc10884b91502121601189ae882f23f458588ea81b30e4406c8137876215242b388011caa1e043c482c90eb61cfc10883cf06ae272a06cc3b1072215242b38e5501430b24482404f800603ac2a481f10ace11a440087810f061e243ad86e90e7e084400e86350922105c02784fd121a12e46de90c5027604dc05080d90daa20b424244fd8a920ec428f887f0a460e3c27e83cf06ae286a291c02312bd147e2a4891d0f3223cc48984fd874a0ec41c78e55098b0b1422644b98046252a25bc2cd15e112c61d882c90df512ae35487fa8023295c2a584690ace15e433787fb003a1aa431a88010f021d6c248840f0a0612fc00842118af23d746e48635095508161c8875482a315e40a88205016e02c429c8211040108162bc815102c21c241088539040912ae065841682c30e9c0b081e686fb159c3644205840a0df43e28d9c892f15e420a84fd0a02150c58d861d0c6d124e6258cbb0e9233021f1c19d0cf20f8a226c7b90899117e84d8fa4881b00e4206444d9f821ae2225c6410de506163bc82f103091106339860c882f159c7d940ed986a2e9c0768bf28793174c84c43ad8a6214bc28240319d8600c2152c5771eb9098601c803509c500c60188636840f016402e8fbc81f70a9407d862a8343006c00690a7040d054e0a98b9304c206821c0c1cf06cf137c23143319aa20cc41288ff88663325c1218cac862316f43348bbb04a63552182c9311226427447942ef8a021a120d4c1a916b206f45b8429fa04a06fc0de8b5c84cb169479840ef8a7e03ba124c711039908d661282a283df395c69e41a184922e520c2c271004a11ac070416f960a000a07fc5310fca3eb428140fb854a177c14f40ef8c860e1a070c0250dae026a060c26f0dbd021e8268f731d4902162548a0c80bf0b9c09e85a28017111c21e8bbe8007000c0058046809311a406b83ac808f1aac46c400b808e15f425a84a500061aa43fd800a808f1aac001402f81ae03fa008ca590a36249a001c00301de000c2be8011100a2c9a005c0e51832033c068897c8007004446c8011100a152c00183fd133615a42c287811b9a1ff45014003810e19bc2bb8011100a000c1d2800b0afa011c25f802f1f4203a428184b501ca1054575804905d60c447ae40499d6e068400d80c105c62cea023c66f0aee0044402800305de0e94005857d0ac212d402f8aeb008e3d745c38b450109011e2be84b515d60394337802909d6011c0f78c74808f15dc0248eb7034213143d280470b4e1032043c54b0cde004440280030afa12e407083fd0be638ac11a8175010e2b9c51d40e180222014001857d123e00bc070408586fa0e14138867b1a6e3c22008c003010a17cc008857d096a012c66782e31f4a32fc1248caa810b03ec042800b0022435c7d081750096159c2c287811b9a36ec45740fb810a002c00890d70afa039425a804b0ace30642c28b39110e1e0428d8dcd1cc222fa042c66f010903be2be84b5009633fa042c003005e03bc0058003074a15f425a805f8af2075c7918ec11636017c3be88070ac2150c27e808502dd03be008857904ca2232074c4bf0a06019c75c40498026016407d40118022) (q (ReplayFast.packedGroup 6 0x16e4f78a1f1bfe262202aca5d0716285c10789ac804f1884318829b0532069c13281ad0d7e0aa475085d30c56186c01384dd1a6608e432281a518f6321c63c824516c6042c2298470804f069c0d680271c960054004805b03521b747df8168804f1a040d386bf004e07042648a8508a632946658c91199a015401440278d02069c35f8027035a0704085845300fe01e40c281e70cf506160b68e97152e06143f28645190e11c6604848f190106161e1834b08e20612154c63104ca0aa235fc35f06c2287a154c2990d7e0aa402d8ea48d7f0a641984107820e3c8a35cca5d059a285a34eca1912ba1a7452046a786ae0d7450c402f805e150a34fca0b129a1a744f7467b835a05b433d8c4d1456255a34ec5571fad1a5603e81ce8bc701940e642f1a06a388429c414f8bc60712099c2f1029e04ca33dc16d12de313208dc499023519ce1a98a388c87032c39545b18e2a3a7217ec2fd215d0cbe1979034841f2c5c107455588d216c2110c2211cc1069e0d38a6c830f02ec29c8709030e038224dc229039912362ab848c866f0e3c24d41a7834e297210bd02102b21d340e441a7814e190c10b8a170ce6292c2aa86a90d1e069c4d68f231d82207406480cb02ea196431a8355045e0b3419b41a78ce6292c50b8391034e0ea448c80bb03ce28c409a8e030e360bb639b82ec8aab19cc5258a17072215544d68f231d82032c0ba816306aa0b3439a8e728ce7285c74689ad0ce61aa433d46739d1a26b42aaca1707620b340d38fbf123229c4518835b0455085e33986a9142e0b3410b89ad1e463b04746881d0192032c0ba8a4b0cb218d41aa8726842f285c33986a90aaa19ec52581a707223efc1d48919017629c451881e70c9204d410b86988cf719c47548a97034d19ce2aa8a1707620b3473641a7834e25da334c3c3214519960a681ce8c8727ac50b82c920fa18c416e8cc28c830bac4c7462f97da3ce40e7462d9c56020c6ea43cf878639147ad8fd50d4d05360a6815b0049069e1c785571cc21bd46e686e90e6a069c1e786a90c5a0bb4525462d9cc21bd43dc856f08d2137433886351b4e11f484b43cf9cc2373439a86f50f7242cc6ff86d10c420b147388a30841f207c1e783b113010836106820f0e5118362b886e2892b1d7424a45f7872e0e7447645f58d5210422efc4690b621eda2e8c5751d820f1453a87dd0ebd16c62b5901e8b5b29d42d640a18142249a2cec57516990bee13582fa85db0ec4176449b8aa60d6c3bb40ab8156418c540433f87620d3c1738ba904150c7e6e4819d1ff9080e1a7837c834f155c86241679b5e10fc5e540a7926e24b40d3831f0c62241431381671126029c10188fb067e15741d18b3f0b61059e482862703f633e40b3849b12550cfe0628be7067e029c05288e8867f22040558884863f24b42a79005112623cc32786e71b9a0c7c47d83bd01c50c7e730890c84070b0476441a7834e24dc49386a9063e23ec53a85ad125a23cc0e8881d0cce19b43fd893501920f140eb85730c6e080c82d8f930b4e0cfc498812f0ad612f47d386f10b3a154c5998912863f29d448e8391121a0c1673083af1b9a1cd4176c355059a0f2a10ac5d9063d069e49b81a7125904960928006834f29d449382ed042a3f242e888fb0ae60f1482d820303ae1f7435681a7019220747c9812f0c021a4418245d1923a243458b839110e1085648286310c4e0852176c2ed125916b635680c90fba15742d642ed91262cf448285730bbe23ec1e2890d05da174447945df921a20346ff45d18bee1ed22e0c66f068116b62bd83c50d3d12863558a5686730d5c166873909410c6e354823e84ff0e9c1e2857b01e63b0482d8f2316523e4456c88bb04fe09cc064831b1635058676083391e46064c15b81610a71021604288bc8b47152c85944978d5e137430f8496848319c458d885d0c0a0bac0eb83c30d21007e00f80030a2a29aa110cdcf04170e341d88c56803f0884105801e844303f400f8eb50006088428a89750fe227a2110c57d000603f400f86a91206088207ec01f01fa0904105c00304150906001801f048218c428a83a3077e1aa44f486271f1228546fa8caf045e2922120c3bf003e1aa4001857d1c2a088628a810281fb000c00f80fd041714542c0416b89ba21747ea83f481fb000c00f8515077e26ac07e85c10d521b9c3788dcd0f86082c33886870c8e2a7c4f440fd935603d435482db217e05ac105866501f9082e2b48e63149107fe1df8671206e3e2205bc33903fe036c11086cf04160dd405b82b7048204ca2bfc00d0fa515e632a868c81e70ea405d80f283c31f043bd83e2803f007c001851503c112de1d8887e83c3159c0f087890e7e12da24bc92f0c6e18142e844858af60f1473f8f22803f16b42d1906f0afe007c24284970aca15e22bfc003003e121424b8a5a8a7f15a41f4449789f61454001856703c21e043c18dcd0f72177c73083e6890b000c28a857f0a7d03ce7608f231f2203cc0f3401f803e41bc2d1400f893a003a00fc49700063f1428a848511ca007c248c0bb07523b047df8f910921007e2a4849d003d121628a8549090a17d2159c5690566078224bc0030a2a239424b8a5a8beb258c5598a1c8b5b000c07585ac8bbf39644db45c192ea2a044f444b7896e28522dec515056916b628a80f4803f) (ReplayFast.packedGroup 6 0x5361fa81751b76053437a40d983d624644a7821101b107ae15a850d1426206c13a89fb038b0e442b4817d06aa0522042c223016a02120a7c2eb074e055c7fd874d029d02166078983010a284c0e28a0303d217cc1d9839103a626ec4a789fb041208446ee8dcd0df636ec193872904f209dc55c40859306280c45881390a460212092c4c50f050136026812503bd053626a894e82071aac50140b5816a040c4f887191405040e05a857d029a040c0f583fd1e463b0406d822900fa288414acec1030215ec1e2905b1e46075c27d86af1cbe0f9414188070ac241420f5c14d03e5040e0f58103029a02d451083a11d1a3b040c083c50af6416c79181d7090a1df41c3844b0cbd0a4e2bd83c504ff075c36683a9005a1e2c82d8fc70f1a112c0f3838716363b7c7bf41eb829a23240a68631176a15f425285a88207053405a89130afa14540818b051441054e8678dd7127d006600c8f950621053613f814d0e320a4c05a827f11b20e940c58e1b094a0a6c0f5815f07fa03d42b286550eb23b3c17182950d52032440e868d0c02185c22c845502a50a5625289650a9a0a542c2429b87fa093c07a429592361e0a149c71904fe02d42bd83c51d8e259446c8bdb13a509fe05a906f048109d633883ce84db296c127c50d14b1090600f8926845b14444714213845a0b0a0b0c50d126102d60b089f1016a058410986ab04823b0479180db045201f44ac8155039d09062a681610762289c2b38233893a0b34865422792aa14344a941878f1e2a5c366814b0a66061a109c16103e7007c489416182c202d410982230c5a07ca111c01f1219084e0788002829b0f142bd814c83e7284c0e2c50d1429062e1e082eb0689058605a857b078a05840a6cf231d82416c06d814d0d2a08a20b0c00302c2007c0c4c8f3003e1aac00183b1126a24b42b282cd02b505860b0827e82bb0b244a3415b871e15342468e6d08fa3952078c2f102b60bc40c5807d038d02f63be8e92813302642a184c70b5e16d43338598816b057405e89f10d56230c0788189016a253c4fd83af05b23cf45064189874a075c1e082eb0312088c3bc821281e3230c4dd86ab167a283205ec0f1056a02f446483b105a21e1c2548a26817b03c40ae83c7016a02f402388a30482233c1c883a5078e0b8c22682ec817b03c40f982b4816b055c7fd8ad7017a02d42978229040242340e241f387620b440d7c4a50f0d03c607883b1078e22c47b2809682bb05742be801f1226224c4868675101a0ec40818e770f0d05760ae889301e224320aec6ab0a960574467895f13f6370c2de89ca82bb1aac2a583c70afa008c28a873d02060ad43bd82e11162386c337815d07aa230a0aec6ab00460ebc1ab8acf0a9616ac2e485150e6e0e445898d411ae20574119832d0c721af41368320834f074c0bb82ab03e60abc1568722833b074c1db8afb0dea1ba435e82771031016e0eb83c501922074791805b1d81066617383b5215e3c020b3c5590cc504be1d9833682231a3c61740ad82fa41e459b406585ce08bc57d817d20f100260068009035501567278b88804f009c01e8ec1015a0b6c318907d1e4601547ca8f0b21c9015603280551d2a169411340ad804e021c01e81071d8215ec1e282dd015a3f2c74a8111099604bc0ce819902ce3d0c81d8f6e82cf0f1411f86811e120d1c1ba82a6825f009c01e80ad09963b0416e81110af60f147e58e95034e1afc04381d7025e059c14a857f1525059e40e86a9034e0f140eb90e504ea29740d784eb1bb6059c1d487d282cf27e40d681670d3e1a740b4816d008608bc7fb84c91a96346403985211c0a2aa20d7c1ad09223e44751816793f21a7c34e822f1fee06ec62e412f804e00f40d381ad010e3b040ba83c503ae1964183869b052200648728275095612445368a5d146225dc525847b13f216e2088c3c503ae0a6c14985d3070e18ac183861b163502b601382dd1d8202b40cc8111047a1b8458d4111804e3b0401e81a705ba02b40cc819d0d7e021c1e281d717063d0c148830716363c941f8846114cd02b601e8ec1078a075c70d8b83052204bc183865e810f043c791405b84e6142a01ec10b1e45009e01382db00b63ce4085811706ee00f202dc02705b6016c7ca863120fa43942ff82391d2a1abc0ff405b804e1abc02d406587fe01941288267173101966ae824f1799015602a806504b609745e64065976e097c6cf405b804e0b6c83e863106ee015411385a50b4e18dc3508671010d01566958d3904ce2e2a01ecb051819009e0138055007a069c35f81ad02220b7405d80b90382392c00a806502d206ba02ac02702220b7414b8ea480170154005816680ab10dc22184451781009e02d802705ba015472585ff1d2a002411c80ad152619c41a4837515d9015616e81a70d7e016c0d68027058a0aa41e186711e120d1c1a58375054e2a4c57780551cc90aa60d382c514ba285c4d68a31149608d60bb823480b7069c02d86bf004e0b146698bdd08a6333c08b82a9010d114e23e8a6c87ff367c5db82531aa50aa602a8671058a3aa41ff897714da29742ab8a310092198a107cc43036e2d6202ac6a900a906165e58431178901fe021840880b7009c162907d034e01fc6cb86a900b6334a03fccd30d4e19cc50f405b80b60d7452e40799dbe198432b405580aa))) (q (q (ReplayFast.packedGroup 6 0x12646e68dbb03f205d406581cd023e01dc2c842d383d60f8c00c84168457056425f83451db107ae00781eb05a63c0c32383090056006411583b30a960f94836430983d6003c18482d3801e00ac00c81eb04560f5453483b30c920b4c1b2422b8a96261c11588ab066e3c0c3238e7d09b2263219bc3cf0ea61f02115c22b0613056455f8ed9007e02c43f187110be108ae4c389a1079e1ef438e8649071a0b4c10d835b06120da4115410982122b0c41b41eb866e07ac00783e702b2057219bca6b03d60cdc47082d707550cde0f58569001e0f9c1c6802b042e290c1788a2683d7006419b81ea87cf0c4429f8a6b0a1a29a21f2c2d711650f560158a268623006418843cd875e0f320aece590f6e37340ae43cf9cb2200c3b289868757012c09c439f8a3229621b8c14d0aa627f2190c01912f504ce0c1813282cb16143c087831b9a1ba41908dba81df0b9c1b88afa801f03bc0b289651406295c2a6800e85fb1e046e68e61140508960c681ca82cb00644cd80ef81de05942a682251376003c4f0422581de0594112842b141905964a78225128d03be00c802b01de262c4bd893d0092260c1c581d10a9a0f440b2873705fa41b2196c2851cc10bc61a782f083d70f8c4d240ef83d6260a00cc01901de15f425a804b0d5e33fa00cc3c50af603bc00c852b01de012c07780c50afa12d431882e1116235fc5f88f651e46032c1968e330fee27821a2c1590abe1e9c27186511da90cb64b68ed7128d0c9e3038eea83d33b0479180db045201f41e2857b20b60a0a077cec11e46036c114807d078a15ec82d8283003102162898968803300641fe808501de3a3407a856509f6012c0f486c913cd07a646f89dd147e294c16b881281df0ff40b0808580323b040c08f230a72055434a4019803200ac042856501de03d2042c01903d202d41938085065a27344a186af0a9a3364181878310b1021645b88a111aa0e4c0e88e8d119a0b9c042432780560c9c077c0ef1e450c9e05a838b03d2006407a8565064e22dc4a189b50a9a0cfe1d882d1122d0cb600c81e9064f238c139d02f12e107a60f48f23005603be54183c50cde00741d58ead04e63a34077430b805627020f4c01902c3143407a40c385ce0ed425c4019803205840618a59016a3a3450981d1148a0cfc4f3416192e2030e0b08019016a154c37487371d1a0ff428680c314b505861fe85670a1a25141f4896a82af09cc76f82f507560e1a061c79913ee12c44e440859d1a233479180cb0d5e023c06482c50c6a0c2c45f40199d823c8c06d822900fa3a3470d802b0d5e0062015c02b05ee013c05a8161181e0136275831080570bdc0b0804d02ae0e9c04283b903a6013c193826b0a261434061802b1ff6403c04e81e90106297a061c32701860bdc026804f09d60cb417b804f0a1a02142b2824f071a202c47143278186013417b8161009e144c28683270056403c04189d6864f0bdc027850d009a13ac0428327065b29e41a24327864e037c45b40c385ee05840268157009e13ac05a8a890c82144c2868775018602fc531404d85ee0584027832d20de14340268c0f12e1013617b804f0a1a02140b0839d181e06b452c84b11bd60132196c2f7009e0584607832c86ef1ad4584420d8f6e1f046e68dc1041901362a583b30ad208240268df6841b07dc026cdcd03a607e4106804c868b15a40258e8101ea1e046e68afb02010cde3c187b907ce2692196c50d13cd0c9e4e6850d139d0c8677e8dbc8623269c28689aa860f14344ba421f894a087a178c17d0291030e7fd80c3186e06aa176c7ad0576182428442c3803e09da157c2f702c10ab62a6854911e10aa61cc854d03bd0a6e167870c82c341bc0b0428b9cee16120c4c3990515014e1cf805282c3013c0a6801f124e062454a816084ef1aac49340fd95f62472027c04f01fa0ad416d83bf1b8d03f60a680b5009e09dc4d583b903a60e7c15480fd053627a41358b0b12ea055c7fd809d03d103f607e8934855309dc535429b8d523e620f4ce590736189c0f4428d9eca1ee41fb88a284ef2c140274211867a07320f4c7b70f7e1ca438582e51da60a32027c14d016a013c2c086a902b704942508d330c6a13f2092c6ab1335013e0a680b5024a03d452d89ab0762074c2b48a6b03d20e4402789e9074a24644ba815b0ac60b146e6844d03f236ec39b82ad02ea0fd46ee8729064e29220f4c01f126905765808dba824b053405a8211000604940f4815d056a0ec4166854b07220a6a0aec0b5029a08440f4815d024909d64b8851912d105761c8854b0ad2000c1d8827705360574164827513c10a6e13c874b093a25b20f4c125000607a413b4279871e059441483d1026a2b3439a80831b9a13c40e54125800626941d88279127a37a44bd83a50a9212742b383e3024a432a13cc1e902de22bc808897a84ef15a41d8816f156a035c0fc8dcd0e6a396a108c99b0ad2000c52b821103d2259413acafd0ac508460b788d915aa274a0f5c99b059225ea0e2c38d1015053604289f081b302fc04181350a3e0732042d06f0109014e1fa8af310ba125c29d8052810b02d41118103010a260c50181eb12320e940a689fb016a040c4c18a0301b2071450a40d9844602d408180851306280c06c866f0aee284c3ac8f070f92392206cc3a503d624640a680d913f5) (ReplayFast.packedGroup 6 0x280c25080b98aca035c05c406586a2019209ec4eb0af63c8c76083c520b6036c0c0802500fa1aac0f541338d5616dc50141078d56274a07fc6ab12c901961dc806481632bec0be81d3071606d41a782e7016102e67d384ed08690286789841b00c7018c08c4031806224941614031901200c454a89190a6a2e5c3558631094215f452c89d3027a294431383f9095e36c2018c4a10062388c31882dd00d61aac51089d30c4e086c69282c7140500c6355824e80070134001801f125a0acc1114003809a04cc00184fb000602e47f54003809a007c47d801f009a249c026801f00ee041c001838b0af63b041e2905b01fe159c0a9890d076239541628031014104ce00f88fa820f007c0268077003e041c08ec04d124d041e026811d003e159c0a988f3003e24342c283b103c102e616d804d003e041c043892d003e054c31889050b9a2fea018c78f01e604a404282b70f1e0ea40188265028d02162bd866880ef0abc05a88f4809b003c03b8011810a04cc008804d010a02e42b4854d0b0a1e043c18dcd0dd206aa099c165010a00440268083010a02e42b4854d001e16143c087831b9a1ba43dc84c31032375c09a809d0c8e43242738403026628ec5738afb02ea3e842f641338266072c1128175004a35840fa80cb013506ae730837082cb02e42b4804d0a9a021409e82fd0b09021605c83b3009a05940d58acd01060ecc026808504f20d6c166814c82cb15a4026854d02c906ae1628278817306ac4cd80b90356078c0418f2307fa036c06e81ea83c708340fc41ab817207f40f180831e463b041fe808701b603740d5903b008602fa0f1c04d058a1534566820d03c60ec42b390ca841b3c8c01e80db01ba0a0a05cc0b903fa266a0ffc1e10b0907f62b3804d0a9a260c1d88233134902e60078f231d820ff406d80dd030208a40fe807d017207aa0fcc39f14a107ae141826c817301f405c812283c7281c28c8a12817315f425780b9009a1e0c3748dbd026a02fa05cc567009a153400785850932048409180db0172126a0f0c3950f062c343c441df816a262a0d5c2290a81061e33783ef1a6502b6173835101590136007804d00ef0b6c7f5404d801e07840f180bb12320ea40f38e23026a013452c8a210a1a077a026c1e1001e388c48c804d030e06ac1598077142506ae5068a690d6e2a9a0c3c14d0566289a026c1e1001e2a5c2a28e231232061c0f1898b009a269c4d5864909b206aa0f0c1e1127a25b4159894e83c33c8c76083fd01ba036c114897500fa1434141897083bf296c1f981ab9d9a257a056c3b7015906361d983ca81570e6405541838aa20f62079c18701e505862b78da682bb0e2c1e641599cee029a0a9ce69014d053e48c814e823b007c15640ff8a96029a06cc1ad055d013e17b804e803f06b400f40b1876a0aaa042c38f023900ee29780fe803312a4815864e801f0064042800f00762a2406c897b0ad2056405887830dd20a34327894681b30364041800f00561abc66c8b810c5e096c65040d9801e021401d8a8901b200644bd856902b2251c4ed84a702a5056604289e082a716143c187b902b2375a06cc54d0a922502042c15302ba15a40428b0b009640b44704085801e1abc0a9815d00760214015808301b201ac1dc830102990576007803b151218c43578f3512d9056632386af0a790216042800f007600ac58286af00d632840ac85131bf505661808a2e810b003c01d8a89160a02144ba4153801e00ec5448019127a2c2c4d2403b8076279c0a98809001d054e01d830b213a251a01dc00f1012054c13981530076238a0a9c03b001e2c140b0411b8422073a084c2e712bd00ee0078809007503662b481cf039a04d40ba90db055100ee084803b01b200ac0ac8a4504360d4464890d11e723e5482641098a8e00ec06c8159021202fc09a909d07ba257a084d09d04e900ee18880d9072600640158109213a152c01d8a6f0a26298a084c30712e100ee0418569021202fc0e6813502ea060c0b8803b03be1b9c3748dcd0f0607d42c280cb023503660078b0500560064007898b044e0e6c2a58569035a1abc0a683b901b207b43238153041a143451741599d9a1dc486680831c51047e33884dd03fe0d1c0c686e0821302fc0418f29039a04a40d5407783c22a9a007c077001e274a03bc077001e006429f899a80ef295c007c0770212003c1c8811f076615a405887890e7e22c41e8411f8db222d2058c5490b0a12a445c400f801e01dc08f815902ba07ac04180b11d9a07e416589c683f3152432484d9020107ae0ae81590a92047c007810900ee08ac0f589d70c9213643ff89c283d715241c88569094e16143c4873f01a5057601580771381056608f800f00ee00ac4de854b02b2020c05889dd0c92136476689c482b301dc007822b13aa14644ee411f801e01dc08f815902ba27a20acc159017d0576084811f010607340ba8dbb0dea14343dc90e70b45047e00780770212047c18585490ad205744ec84a70b0a14643c489e30e7e085c3cc89c882bb003c03b810906160e442b482f102ba085c28989c282bb144c28689d6823f00ac1c881090ad201dc00789bd13be0bc428689c5042e2772058c159157e3f6476c840301621c42084c32100ef0b4c03b810903d501de0f5800f05a60ecc2b48e59106e057436487b7058a)) (q (ReplayFast.packedGroup 6 0x2b402585850f06160c37482d1009d02b6003800f056a15342b288c30762012c0ff40ab800e00b4008800f056a152c1c58565008e228c19f894e806300b402380070022003c15a85650155002601880088033011c4794009815a001c2a58019056a003c44987470011006605685650a96001c05c88af01aa00644d240d5808e24f205cc54b000e1d1c2b280070a9602e4179804b0b0902e602388a2815b00b4003811d00b502ae2a5800712ca236400c8a56808f001c001801f008e02ac05c80ad01aa001c4828b3d1259035602380ab003e224a05cc047015602b400f80b9056a007c2a585650716001c0ac85850f121cfc195890c8173011c0558892808f02e4056800701aa011c457800906ba03bc140836281df0b5c4bd4047800e003c056856901de011c73b813881df0e2c1ae8b6d0292121c07a40d5815a0e2c003816f01ea1594025854b0b0a1e2439f80d5036222ba06ac0070096152c2c2878901a71cfc1c580d2817302e40b780ad01aa146c00440d58a96001c1d9821f000e003c4718313112502e605c80f481870f0c33540b98aca02b4003804b0a9616143c08dcd0a1a269c59288e2815b001c001805b015600b412040ab878a15ec17b800704fe003a02dc02d0a96001c46c899b14062014365404f929e3c14506404791260b5c482402d803e3f1401684fb008e00b405a8007001e00ac2fb890511e6013c0018892809f074413590390dce1204357823f123900c60038002805b1abc5828567000e003c0158009008e016c1358031073624d47f8802d122500c6003800f0056244c003800f11e60024023805b006218d4027405b800e003c482404f9cc218fc2db4031808e2c1435084dd0cb200c2023c007001e2432018c007001e23cc1ca80090ace24d407e802d0dea0db413583031fa62402016c3b90186016a004c007001e23ea003c007005a002405a8124800f001c2528046800f1aac0238031000e00b4004814d009e143452c8b03013a0a6a003c02d0942011c0f880070afa122407f4047805a001c0234031805a0024018402da0de00b400481de805b002405680ab029a0b3c06686a9000e2c1407a87fd0df21c4c37b8725005a42fc0048a1a815b02b4055800700122c1407a880912b20ddc0a640ad80122702055c009000e2322016c17d0675002600482c305ee02b4055857b0d5220741e2823f0172075c1d4905b0d9a00b422540b9801203fc1cb86ab0012280c35480ab019218d400380ad056a159402380d10fea1282055c009015a001c15a81250d56280c05584a0815b1aa4056823f00123e7417380c90c6a041c1c9800705c222c43558a03076a09ac7918adf0c8502b6004812501721db40048107000e011c35488b101aa03d46998635015a040a06ac3b705ce074c0048afb036a1bd48578a028173002435484dd0c6a04940838007116204ca004c6a90012001c87140ad8ffa03341dc85b08013202405c800707423ebc15a80d505ee03bc0e586a9077e37d400380d50012260c4c88351045e03942948c2a8013001c06a8b05056a039429484a500110196522806514250026162856505ee16cc08489fb06a202b40be9061048a094c6048c23187200245494109814a019452140ef8d52137431a80ef127a253c27e896c81df14a433886a909ba0bdc07780790d0d03be7f9867109ba0b146cb86870e8a17e412b861f01de0a9c04e84a50b6503be29785371e8610ec27140b9800e2c1407a80d50a960e5c0778109132224f44bd80b9130504261cb854b0a5204244a789bb094a27ec3bf82e7033904261cb83b90212251c6f289e082131ff437a83b903a60ddc08490ae81df1aa426e80071b2e17e416f87d51d2a0daa06ac007115e2c1447286a91186019446784dd0c6a13f447040c383a603ba05cc26b018502ae0e98e610df21bf436380b880d70ef47be400780d60efc58280070d5220240478707058a0b6c4ba8a1514d627a41358189176a09ac10d80aa80d71aac35480070b02280c255815a80631aac5104007827a001c01886a9217e007c35484dd0c6a41c447d890d120a09ac2db83b91cc2035c16286f906d61c4c10940318062001c15781f28063001c01880d480b7264448e811f12bd00c602d813d077e001c01886a91bea01ac15785651322072c48e811f877205e409b406b89d60694117806518de05ec47d405b827a0efc00382af006213ac35489030af620740648e1b00b63b0458e8659071205d430e813100d6035628a890c80d715140358515123901ae1da806b03a216e406a406b928e08bc56d806a81ab2414035c2c702c9001e09e83bf0d520f7c1ba811f027a1aa404782db02a60efc38380311bea072c00389fb029a051c4dd835100d637e2003c1d10d520efc1ef8389011e0b6c1628707035a06ac1dc81e1143620e44e08afb045e09ac37a8ca50dd21af419282e90a1a035400341e183c201944e541e1877207440f082fb148507861dc82e715f642bc37a41cb929e25644af8065127906ae35483bf0e0e262c04782c505b60f7c4bd837502ca047c4c84165843609ac1da82e706a20a1c347872c82a713ac2be8f23011e036c0858294828f260c4fd814d1e5e284a09ec13d0a2a09da09ec6a9027a137431a831b024a1aac50184fd094104f609e81250eda2bec37c86c70dfa00c407f81d10d56) (ReplayFast.packedGroup 6 0x28b4067898b011a28845418a2f097a00c45468111119204744ac81d10aa2289c06480cb0c6a15ac2348f7920d10236067898b011a0ff4517408d8062033c4c58111119204744ac81d1018628b42a88a271e0a0234373411d858202e2061c0cf131600c40618a7e822300c4067898b0aea04444ac80c3177104460888a21019e262c0ee83fd008904462a78030821315b40bc85be819f00c435681091192033451080cf12b2044437a86e91e0a289a088c109119203345928a20821300c40848913022228bc2c984ad0a2e2892088c91300623fb451680310b2612b428e8a248213033451080cf12b2074c01880451fda28b4513856f022221242668fa70dfa0422088c6e71b9a042673089f0819b00c4066854f1191000e00186b8804f000c01340a78006029a083c00320f9040e0018ac88203000c70940ff800621e207ec0030a4903be001852681c7000c53940e1800624da06fc00314d903660018a4a819b000c51880cf12b203644e08847058a27c406680031462289c05285b309323a3a06cc0cf12b2156481486ed0eae2c4451340d586ae05dc1d982d1019a0cd2067c0031f1a28c2061c0030d5a28c205cc55d1bc200ca05ac6ad01720f8487182e301921d1458e861f078a31cc0eb80b50ae6164c7c98f230ba2116c3be90a7039e05c41878b191eca21aa05cc0b514ea184c11c83e1017103061c882cd06c2063205ec38f0eee417a05cca750172230c4578a7501ca233c11780bd05c6030406b8c2881830b3446c40b98c620b7c7b288c3119e08bc6a382c7117102d602780eb0d5a02d405c87dd019203d431a90e31406295c068856b0fe61d8c38b82cf057902e605c8983017202d402780eb14061b14582863501ea2834067856d217a2cda05cc0b5009e29d43098615047202e406680eb01ca03ac167822f18520b8c16f80bd877e038a05cc0eb0d5a266c36286a3045e3bcc33f80e50a5230c40888c2c816b013c0758a750d5a28ec4af8a430d8a0e7431a90e30c7a2642027c0b514ea27ec1aa82d914ea27ec1d7839107961cdc3748f8d009d02d63d882d901d60f1c1718a750c2608e424c8a75148e257c52180d10c9902b602e841e8157000c5b88c71039a06dc053404580060194055893b12ee29cc4d68003146202b45258045016902b600180b1142d01160018027015a000c3388a31142e398419686f50d521ba47f984dd1d52365c40c84c30a6e1d1404e813509c60a8c0228a92816b000c518839113d602d452582e7033a06d205ac00313d60e4433883c3142e0ecc06b8e61059209ac15c40ad800619c42b683b3146229c40a2909d21ba1aa428781751b2e1a1c53380c30c2a195a055c00300ca25dc53980031462000c7468a4b069e0b9c53680ab0ad6074425e8cc50e3e3e9a055c1e914e10266001897680ef35043d68d6680cb02647f1855b14ea01945138a69033e290a032c0ab0d5a164c2568fe30ab6019403b40ab8d5a164c2568fe30ab6207458e85a709e607ba03bc9ab133e143c4d3406581321ab47f1855b0b2612b453a807708d2019203bca2f14de067c52440658ade07c40e88065015601dc797876c815712f450d8def05fd01960328a2c81331ab47f1855b0b2612b44ba89690a1e25c2046c555145901de1018a450a1e28f2025cecd08a24332023c00311ce00ce00880f5008e15c42ae858f0d5202340198a571dae274a023c003006602344e88a55015a026403b40339f1a023400880f507fa016c35480ab008e00cc781404780960ecc00180b48067000c323803320fa1aa402580470d2502d60238b251b9a1cd44d989bf154e2792056c00313a2086c50f40ab800642d204cc00313a20b5446b40939972328c1288cc0811b004407a866f002203d404980e5002203d436683a901821c44284828f0fca0f4c046805d0d9a004407a80c10491025e0018abc811b05540a580e080ef2c4456e828880b7000c019404d800627aa025c00312f23b5c4d140479df21eda008cf8d00060044018808d003d00c60018a308057000c04640118056004427580308057000c015880914020bdc46080111e460a4c4dc8047142202f4810404780060b5c324855114163a7c54f836f0bbd00ae008802b00060ec47468ec11e4605d4065801f00660b4408086a92186057439a870f0e421d0432c8b1b0c6a3a745388e2313d500c67608181078a3c8c2ae857503aa3a6c5959021013100460088f8d005b000c4d640119f1a006401680310ada0e5c008403180063e34473402d9f1a00ae4048008803f000c47340198006285a008c00300661aa4405400f800629c2004c00314b9001e1c5832a8007001c0018009016a003c06c898b001e036400f400f8012053400883b1016a001c00c8077001e0ad44578773035d0066004814d0022037c004814d0022006415a8009029a00442a588e1059a15a40e983b1000e04e472d80970e6a1cfc2378dcd0a5a13bc0fb401f802200240a680df119100662b480070056003c47f81c511110046004802d000e004402682af1441004600480b500b5002600f8007000600c40088009078a075c02382f7005a001c7608f230032012c4068583015603d415a801d207a06540ab40ab800e15342b2828a80970044449401980220062018c011005a249a008c03101561534003800f005a004415a8565008e)))) (q (q (ReplayFast.packedGroup 6 0x7e00f8a50813f1f94757409d813a045c3d8409d82160b6c013809d0d5205ac791802d001200643b680d706aa304a04ec10b05b60b14791809b805a00246ff8018812b09bc059809b08d603ea02fc0950062013c52b80df200a25b40808573013a029c2cf86eb0e3a02a4521805f0c923e5a04ac04f20de295a027c0df0d5a037c027896d18e6269404e80a7013e004453a8a4301aa2832027c04f03ba027406f8095006229d40a5815914d1025604f8011012a1b9c6e680a3164a2692051c0a3009d0256027809d014e037c261905f026a05f4534404f813a029c06f8a6b017e013c4d283b30ada3ba40bc86f50dd204242cf90dd14d200c409a8655012902fe35680de809f29ac04e80a701be29d440e8a430cb20ebc0bd804f006202c62ac85b8809f0274053809f0022037c535851114d2145c530804f0af1027e06f809f016229a42ad85730b8219bc7e680e91b2a12b477a40b181be1ab40588da512d902c604e80a701622694506873b20bd02c604f80a38fba037a04fc09f14d20274053851114d5027604e80bf014600c204ec0b114ae0d5404e40bf81be02fc53a8a42817f0d4404e40b1948602a653a80de813b037c054854f013a04cc4b6409d81be02a42a780110f660b1474784990d660274058859d1fda26945358155141902c606f86b300620e5c53481450aa6192462686eb0de2056c38e87c314860c3430c8f89043218841d081e51e422782054c09d0062037c52b8a751f1a290c4b6809f033e29a204ec09d0147406406f409d94ae037c80d896d0ab20e7453a8a43075e027c53480a907961cdc37487b90986206409a80b109a6134404e80110d32028c31089e11e7e3dac1718d64816304d405f84d1028502a61668a0c813f3b2c06f401f94b6143c52c4011803e027c3548593003e0044457809f0d523e3445181d111c21f7447285751f26238c25e8f2301960f143528635093215ac2348def0929027e00f80cd0e6e1ee404f8031154e238c00888af0aea049204fc0cd0e6e1ee437481311172046c45181d10ab220642618dd707ee02a404f827b0b921fbc3128737016223641c88011115e007c46182e107621af4093863b14ea1ab470d88cf0462352208dc01f0022046c4574131802222bc00f81310236228a098c0b1019a246c39b40cd816223641c8801f14ea21c446740b1802222bc00f83bd0162405c01840b1802222bc27d88a3077a007c805859d0742238c45c8f9b11c100460588b05003e059444980b10d660044451815d11ca04c42ad88e111c6033479788ce82633f8c00f40118aba004409840b191b2057400f85730162239453a86ad0b8219bc7c6902311460dfc0ac88e30ab612fc783904503b102c646c801f016205720b2c15d003e0604472816511b202c653a88cf0162230a0b2c18111ca15b40ae801f0d4619641f5816482e70e8c0b9418182ba007c2b8818111b206244678353031a228c2ae8f1b026a06540c18b4d11c506562fa801e831b06244678177076e060446c815d003e15642dc86590d4506260c088d9003e1ac47324181803e05940ae835d07660e5c17388c302df069c11a415d8062074c00f906f11b20e440c0901b114615640ae816f0dea1ba440c818911ca15b40c686870d1a19b405a8af6831b1ee432386550d32238c25e8def08ea23820c4c01f02ba17043cd8e5d0ca602d477141818302007c44986ad0cde1a2c34380b50caa237428e88e28183373439a80c08303224c472801f0ae60494116417d8caa437a0b7ce611185059653a88ce82bb1ab400f40cd9f120eec7f78375074240040668f9b0149056e173835120a9056684e86a9078e067c3fd876c82af15647eb40658666036c087810b1e1e19940324153a06a0cbc08785311d0d05361998f8d1e46019406d810d0cc904fe6948382824b1ab47c9411ba03616b2052c04d14ea046c4bd804d014a251c3568c72814b013408d897b024a274c54686b30a9e164c06588b90932278405290090b65049608d897b13d2013409286e90e6e1ab41c789cb009a15d47c989e706aa0ebc1e3804d0796143c4ed83e1116104962618135078e272c4dd812513ce04fc4828b2305ba0fb2092cecb0099046e4f4804d03a615b40a98947024a274c1d9814d120a05e4774811b0dea00c4374905f13ce156486e855b0caa04d427284bb0e5e11a44f0414d809a053453a89ca829b04944e983b302a6251c1c789e9009a2bec1aa8dcd06fa1cd435483cb0b260b6445c8045181e12b40a6412582a6251c4f4804d0a9e22e409289051d1e1ecc24c82c5137605562b68b090f961bd403686e91a3a073a092c125077226ea092c04d02a6046c01889e902f206b44a386b30ada07c486e8109026a279c1eb8655034a0c743468f830249054e7c6804c829b276c28789e6829712fc2b8855b0d5a19bc2e090231f423654301837f09c2411412b411b809a3b2c4a3804d13ce154c375871d14ea272c173835319890416082811a828f0aec2f18e26827b04d40c141398d022a4209bc1c11c963a92099c0110c1a03d2098c41111c9049609281bf037a2d5a092cb630376311a08fc17902f6264208ec2651d4104467308018819f116401c840a818706f4081408d887a381c1a6403180623b2c0618a2f145a023428889128187033c4c587dd0061023601886ad0186) (q (ReplayFast.packedGroup 6 0xd5c1d7802b002212ac0a8809910be0874261800f0c8e04d425f85770cde3e843448503171e139a011c4eb005600441c8804501b2009c0708357004608ec39b802d0f7203cc02f8e590099011e02280d9004e03840bd8031005600241ab80990a2215641d780ff00462ebc10e90a90e6a1cdc2e486e9098604ec023865b0cba192c3d087a30b421b4c3128623015e02440b18018808f0e4402280d9004e03841d78339003100ce0238098804f009c019801100a6001416e402780a600cc008906f004d00ce02d86af0056016c35480eb008a036400483af006200cc1a780991c02013a029cfeb0012014c00c804501b20d54523822f1f9e30cc03b848f1add014e7f58002808f011406c80bb1f7e0ea40f3813d001d01160298031011e021401680970012011400880a3008e02641428b24814701140088085005a025c00483b3011e014c01880f701c101160298031012e00241c58085005a023c02280e101460d740ba80aa808b011404c8053010a00b404b8009011e00c410b800f154e034c3e14045810a00b404b80090766023c029803103ba055c84e804501c239f40074097812e014c0138fea812f0044357805a810b41c474680e10032023c029803100120ec4042831302ae003c05b8098810b002404286350022025c00c80530062023c74680e1096e1cd43878671063e03d43ad856b0fe6013a047c31b00a61aa402d8011004e023c3548e65005a014c02d8011001219c426e8ea90c6a011454b80bc808b00241d980e300620264022855912220382029c2eb00a6002405486a9063613747f983c310ba00b431a86050a761a4405ec04d0b760062054c0bf005a02a405e40bf8ce20f042098e451d2a181404240a9817e02a404c40bf80a600241c880bf1ba6038a05fc3a703aa0bac1e18b870cf20a947848fd5069102a6029800907660fd40ba82eb015215bc0fb40bd80560044029800905d6038474685f3029e00b4071809907660fd40ba8af901531bd46e68a7704120e9402640a38062009c760802d01520eec1ed80990b3e028c37340a99d8200b4018800906ba02a43548e650ce2038c1a5817908020502059c1b718e102ae2b7814881530e4411d831301c63e8400740a39b9a0442024c049010604140904021804231140dc8c64813b28f44b48a5114c60ebc05e408d9d76163a043c4d1011901960138cc28093020c2568122807b320c0db8bb28037006c2228443085a2f1a00dc185088e10cc6d94005800a075c00d80271e460f1406d80dd00923c8c06e803d026d001600d800505b60024016801901c20304088401b803618d42b986ad0cd20d041f080610b26045c279904c805f11dc02f401b803612643d8401b803600bc6718cdd0cc2045c2568ee316e6337c1338cca805f1ec402f8065095a021c3308117022a043c051843d005e099c5ee84ad08e6267c0b08a06805f1984771810f022a045c5a58b4f005e11fc04e8b7a81473b8c5bc8be5183610fc771802f08fe340404ec29915562e0a032ccfb022e045408784ad010e2df45f48c1f087e00bc23f8d0b0532326c122825f1962283c681402f940a035c4ce401b9f92001400d802f0ae618cc26f8f6b1cf605b409580a280af14c47a3402f805e2a1402b80651e8600bc34485970661015e00d8065005e00e408580570bc216547578b9b013a0d7c018409d999e304c2458ccc80cb00bc00d8ecf00ca19542064065807216542c6853709ca1032017c1a900ad006e2568e39022a045c02b8fc9000a019400f84df00861aec5ff84db0812156c2d385d70d1a161c01782a706f20e942a18169003611b2032c4ad1c72045408b80571f9200140328dd9080e10242ad85e1013a163c29b84e509c20c8c051c3a506310276203855b1bb238e42c381a909b63a8c0178bd880cb010c0d44057800a029a02ac0ab037206fc5af404980ae0a4200fc20f037606cc5af4005800a0f8404e80a3000a017c16d804914b229441fc8fc912ca280c00f845f1d9a28ec117805500621f646534055828a015462f8b5b1c9e111c63140558d76329a00fc0a305b6007c024c0051f92028c04e82c50152012450989710762073c09a80be80930154002804905b60194791404981660274054805f058a0122059c055000a3f244ba850f12d1015602a80a9000a3f24051809d058a03c402f87d90166032c4b4894f07f2117c766879d12bd032e078805f009301241c783d10e6e1ba43058848816701245318a1312e212345c4838f0aae413c1e885f30e6e29143dc8697045e11fc6534055858a0b6c04e80a3000a3f24022815300aa413c05981cf039a04a40b88041170502ce16282db013a028c0028fc9008a054c05980558062035402a803101aa092c35d81ce815300147e480a3013a0b6c16286a901520114018857102a6104429880cb0322063c03480cd0a0613cc06a824b1ed22e0a06aca63133e04bc4b440cd8d5238d471885af0b4a195c17740cb838e141c2828f291ded02a604e80050d52073c0f683150d5215cc53a80610381001604e82db004e002400c80050d5205ac06c81cd06aa026e1178ff519490016051800f0aa20b6c00480190762009c04e82c5013602a417c86471dba00140e740bf87223c7a059cf61039902a604d835503160362051c0a302be3b2c01340a3813a073a017c385005d) (ReplayFast.packedGroup 6 0x3362b98002814715d4001409b8d5a000a041c58f000501f62c48002804b020c03e80250136042c666409b804a020c02280a30226026c5f080cd01a2336c08e810101f5033665e8a8504c633b204dc07d010634b402280f70156026c0668a851c72095464b40cd800603440678071091e338a051c003008a18cc066803d807a33ac04d8cdc807b028c01e8cda804b383c001808300fa011401285930c66163435480cd0171009600180451a5a38a40128e6e821702ac04d8ccb1e3a334204ac10b19d60254676410b814602ac67b41098f5a2e0a026c463009901d630180639c62011402e806280d312fc0348074807f011401c803e8167025c6bd406d80da06fc05941078bba103203bc0770021041604b8095174902de05b80a3007a2ef201fc03f0245014e0298b6b16f209645b7410188fe017a07bc0af0156026c5b78cc1150a32ea038c5f90c2e1ab403880f681ff29d40014025883a16940898045004a3e0207ec045024503ee670809b19dd03a6074802d015e336a07cc0f9177e02bc6d440f9805a026c5e240f78cc221da079cfed000503c67078ccc81df15c43d680691a5d03ae3408502808b011400240d581562dd2069c0eb16f103367b68cd5024502e6069858901ae0352054c191013b19dc3f24099813a02a466f809919d902a605c80a919b502766758cdd013a33da065c0cd0176032a075c0bb16e503a65ba809b16e5038e03590090005029613e80a481c30344021847880f301e400140df82fe030206ec4ad0005035606a8cde81b73c4c6cc812081b315c42ad858f097e437c27185e10cfa016c7d580d8816702cc5b840d98812039c130805a81a30344676809b19bd035e05d809519b9035601e8cf681a733a405d8d08804700e401140d1815602ec66d40cf982e026c60a40cd9aee026c6bd40cb815635ca064c4230c21030621180fc817f108c1a140bd884603ba016c43f005902ee21e802c817310e401640b7888a00b2058c517005902be219802c815710c401640a9885e00b2051c42d00590276214802c8137109c0164099884a00b204bc44700590256221802c810b3db409f407981d602e2033c5d7019d015e2ae87ab006a1e12018c0030b821ab4018866f1fda10443d880850fca019c71b80790d0900f621b802c806300c4001403b80ae00f2018c5770cde1ab453a87dd012e1a2c05a80950b1600c40c3803a812b19bc356868b016a025425940978cde1ab418b837b06e6170434580b50bf2185c3298214800b0b7400282e2812b1704356866f082202141f08de70fc9024628e802c811f164c001408d82521acc05a808f03860234847857920ed023e04783670d661084345408f8d661a32046c4fb0c1a05cc0d2408b96aa2d441218b52810b15c40464077894600b2035c2d900d501ce60381b3181101ae1678a0280cb01647f087bb0345016e0e781a9014d007e0e3801e802b003400a808a80af06fc02b400b8016119c016405783722d92012c03700ba3c4c02b83a50112022c71080950049015e20e80371e26383c7c58dc51c72015c2d285af0335015e2ad84bf0d823e3c271405380e600b200dc465003600b2027c0671e490136125802d805a01260018e8f03f612ca023c6b3000500b60168a50808b153c001402d80061ab45038da5005900ce7658002806314c46ab401f803e029a016c2cd0d5a00b40538a750ae63e4c51e8357078e0272016c6ad078e00b41fe8593029a12ca016c39114ea28f4182899e802f005c001402b9d5e000a013c0f90021008e2048767080d007602b800280331634001400f8ae2000a004c7b10005001e25680488007000c02280d9004e0384004802d02ee001c1a98c71160a0692004c007001e016c004801112060132007c6af000d002600384fb0132074402280d9004e03840018353103a196400781990031001e00c8009003a001c016401d80060e2c02280d9075e009c070835305ce05ba003c023008a036400483af0006009c070800705a2004400e86a90956207407180f30cb205ec0588098803b011406c83af004e0384001835302ae00ca003c023008a036400483af004e038400183530062001c00884ab02ce00ca003c009004600c41e281d7000603ac02d80d103421aa400387350e1e007402280d9075e000c17b802701c218d476f82bf05ea09a41c383a9005500c6001804501b2009c07080e302f600c4008805b0d5208bc6a24031808a03641d78003004e0384079802b82ce0262011c05f0012011406c8003004e038402682c906a6081400182f70d52016c00881070c620192001c003004e038402280d906b2003c6388019008a026c06c400f804e038402280d902ea05dc0bd802d00d6038a001c0310012003c07180030046011a001c009001e038c02280d9004e03840bd86a9009e0b94001804d008a036401380e106ae0ebc00c820b04421cd4016872121062072001c6a9009e00ac008800506f60064004804501b2000c6fa8a46809f1aa4004800f01c6011406c802701c20d5c00c804f0e6a373438787211dd200b40eb83c5019220745a186010fae01341648270809f011406c802701c200241c88357075e013a007c0090722011406c802701c20d5c1d7800f009f000c1e5400f808a036401380e10e6a1cdc6e6800f1cce00b2007c6e9008a036401380e10012))) (q (q (ReplayFast.packedGroup 6 0x35ac0818c64802b026c00a802b003e0724047800501ea00a42cb803308b613ca019c68d005f3dc4737402b8002042c20783ac805300a4345401f81ee3fac01580711e66011c015802f08b6115c03d8f89046e00cc00f868c806700ac81f807101ca005c0d68c1b180a040c60a402f805601c4259402d87021a32015c1cd039e001c07b808d096500666258cc1018632ea005ce2b019e206c3ac8dd508ae0062003c045000e002a00fcf710661000e0018008803b000c259400b8016007c789801d00060252014cf11182100760058a850039009625f812c803f002c00e8cd5000603ea005c01d000600fc07e801f00163c7400d401f819e3db200ec003008a007c047801d005600a409080fd004a003c3408507067a016a015c003007a383c00fc0030132023c00586a901710056001808e8017000c0228019001e036a001c00301ba0052001c01f005a002c06e8002803f002c01580dd00e900560158045006238e401980851a520292006c00d015e02ca006cba301562e9a005c01f005e011406e800b001a005401a80a71c7200e4029402f81ba007c0198406803f003400a800b0059005601580dd00c5003600a860901ba38a42d2800b01ce0034016840500fe102408a8039003d00b606e80d0801b037400a8e29001618242d2800d080a0342006c0dd1c52039c08a8037019e028c06e810d040200bc032800d0812130200ac045002a00b408682b0805b002c2d280dd005a00de01b804c805b00ac02285a501ba028400580dd005a101403f80d8802b002c022801500e2093200ac0a70016005450a84410c0e046a00ac0dd0161002e00585ff0bf617f406e8045002a043403880a7056202440588a13022a285200ac00b0b4a037401b80dd0bfa03a2005c0450056037430b85d7001604647ac80e88017037430b85d5008a00ac1e485d90bae3bfc707810d01ba0474015804500e2005400586290149002e02b90770562002a01bc07f00b500ae01b802b022603740748f61039a015405340378056044c06e802c805703740228037022600ac08980dd1ece011401b8b79015e33b201bced50b4e364c2d287331c723db47188419001e03cc25f812903aa0de41c282a1018d00d606e80e6805f2a842e580350782064c241401f95de007a016c0d3012e00b466f402b812e0352014c0b701f100960228f110b36048200bc5290021002e5fc8a128003019c0158001005200dc05d800b002e333c0178cd2802f183c22e8415001e006427581ad002e021c62981c304a232ac04e82ba802f003c0058017004a13ac0d680c10ed63844735826304ba00bc5f38c990126330a01bc02900560004005806709d606b401b8ccb19c2170c060876f0f2e032412885e9194e3c5c6714037805200ac000806701ad00a6033802919be383c007802b0002023c00e80ea8053003c0158001011e007401b8139001e00940148f5101ca00442948c1a8053012c007800b004a13ac0d68f7101ee0014008806b1b0635f40148d808097003c00c80a9001600740778b4100be11dc680403780560004033800f004a00dc707807719ed00de047801d001e140c34080d08057019c007805900ba01ec0938531010600ac068400180ce06b40008081006a00dc0258c6b18d2383c05d8c6c809713ac02580871995012e0788cd0806f000404087ff006e012c3d68e0f0661012e01b8c9301021ffc0258bb1048632a2025c08101c1000600780250112114422d800119da019c66d81ad09d6019c0e1804b0322003c01280890b8e021c060876f0f2e094463082bb0bce0322025cd871b22021c635400180ce003c012808908b611440d681c9013e3dc4028804b00023332025c00f004a012c044405180a236ac2e78db480a3171c2e28dac800313ac65482511b56322c6da80510652133c06080df0ed6000470880be813f003c012808908a2116c04f80c51b22090c0258d58818b1144025825d048e353204fc45108b634d469382511a36012e02582ec80cf003c012806701f6081c7a040679ed6003c0128ac51926019c0078025158a3332033c067001e0094562825d19d9024e14b80c4805300a41fd402b8d021422014ce050181009e02f849f0021002e01580fb005204ac00e80270016070c04e8107005600a407d812b004e002c0e1809d04ca0aec54d809f01c6024a04fc00f0266002a013c08f0c6200a4340809f038604bc14c829d0246009a097c08f0d02027c0c880290386007407781c08053023c0978683005204c2099c025002104c6547801d020f03bc1984029825e023c07d867d039e041c0078025153600a424980e3002104be09781cf039203ec083800f004a00743c9808f063a04c401b86890a022a92098c00f026104be0e7800f011e007409781318d02383c281412f81f600ac04781cf020e1aa405c81cf039203ec083845d0a021a242ed88f88257010c71d40e780e2013402d81cd00fe039c2d281971d12051a038c0cd0049000e03880028253313c00140ef81de000a05cc0b90005036606c80028047008c00141279a5e000a046c08d0005015e02b800280cb01940014007800e000a04fc09f000502d605a8002824b2ee4001411b8682000a08bc877000504566ca800282231b0c001410f951a000a085c411000504067c9800281f73ac400140f79d1e000a067c55b0005) (ReplayFast.packedGroup 4 0x124006800f0352116c07b400f819a000c0248047001a049400f808d178613a4013800f089e00ea007c0cd0006012404681110032011c006801f024a2f0c27480110c2603fc713800f00823a6403780030222005c0454019819a000c0238049011a003400f8125178613a408880ff01ea047c5af8049011a01b4006401580d600460018010801f0094093400d803e029a005c073037a06e460140078002002c006800704a6328a006c7ad1d9a1002003c001000e00340138ba4801b0004006800b035a183c2248ba10b8e040c5ae800f019217ac2f78bad17221eb433b8400801f1e5470580c1017a13ac267840117563dc45c2400d8002001c25981048017002c000860f001a006c00a807d0032003c026805b039a0e0402186890e2213fc0ed854308d6135c2f2833080330004307804d0016433400780691ed6323c12f8b6e802b0004307802d0019002e000860f009a00547a1800b1ed5005600380f50c1e00046478b8504be2e8c27b84f516c208f45d64001800e009c0198015000200640198015000206b401440018002115c65f40018066005400080231afa00ac0558039081235e42d280ac8047001c2594001806600540008023081e032a019c00700662da465f4033800e009a015cd751afa35a40618c66802b070c00a40299aca)) (q (ReplayFast.packedGroup 3 0x13e46bd8d85064e3874009801a802f0044005800501fe003c35480190016029c00a8009016a00bc01040118016001407f8015001202d400184eb00220074053801706ce0a7a00ec0110016001400a8009016a00041c04011800613ac00786a9009e108408b4009803a0022001c031000500360068010803703b40084003800603d200cc0cd00c1004e0018012802f000c748400f8022038c007809b1991003e0058004801b007c03c400b819a011c08080cd0006003c023868d01fe049400f800b1786137c7b884e902120132005c00d0352000c07f801f0016414c777810e8017000c00f800d022237c400b800a801f) (ReplayFast.packedGroup 1 0x480b5001e1aa43468009016a002c00184eb002a00140088017001a00040038c7f09ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25299 : (runProg 6 (evenMask 217) (s25299,get4 s25299 0) p25299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h62 h80 h87 h92 h102 h103 h108 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25299 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4168,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z772 u80 80),(R Z5537 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1736,Z7033,Z1736,Z1736⟩,(R u113 Z2612 113)⟩,⟨⟨Z182,Z4733,Z182,Z182⟩,⟨Z1111,Z5978,Z1111,Z1111⟩,⟨Z1945,(R Z7344 u92 92),Z1945,Z1945⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z377 u16 16),Z4954,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1322,Z6378,Z1322,Z1322⟩,⟨Z2235,(R (R Z7474 u16 16) u80 80),Z2235,Z2235⟩,Z3495⟩,⟨⟨Z539,(R Z5230 u87 87),Z539,Z539⟩,⟨(R u93 Z1493 93),(R (R Z6792 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2441 44),Z7673,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4347,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z5604 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1817 u103 103),(R (R Z7080 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2734⟩,⟨⟨Z256,Z4761,Z256,Z256⟩,⟨Z1143,Z6050,Z1143,Z1143⟩,⟨(R u39 Z2035 39),(R (R Z7410 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z404 u80 80),(R Z5003 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1359 u92 92),Z6478,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u44 Z2263 44) u60 60),Z7500,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3572⟩,⟨⟨Z559,(R Z5278 u102 102),Z559,Z559⟩,⟨(R u93 Z1528 93),Z6819,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),(R Z7722 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4475,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),(R Z5675 u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1834,Z7166,Z1834,Z1834⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z295 u102 102),(R Z4821 u87 87),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1173,Z6130,Z1173,Z1173⟩,⟨(R u109 Z2116 109),(R (R Z7428 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3325⟩,⟨⟨Z475,(R Z5093 u102 102),Z475,Z475⟩,⟨Z1403,Z6606,Z1403,Z1403⟩,⟨(R u109 Z2326 109),(R Z7567 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨(R Z586 u16 16),(R (R Z5439 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1591 93),Z6842,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2522,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4599 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1006 20),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1867,Z7218,Z1867,Z1867⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4872 u56 56) u102 102) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z6302 u16 16) u80 80),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2183 u108 108),(R (R Z7448 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3417⟩,⟨⟨Z502,Z5141,Z502,Z502⟩,⟨(R u20 Z1430 20),Z6767,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R (R Z2381 u102 102) u126 126),Z7624,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3684⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5477 u56 56) u102 102) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1656 u80 80),(R (R Z6937 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2556 113),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4176 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5552 u87 87) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1761 u102 102),(R Z7057 u92 92),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z190 u84 84),Z4738,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1118,Z5994,Z1118,Z1118⟩,⟨(R u39 Z1983 39),(R Z7351 u92 92),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z383,(R (R Z4970 u87 87) u102 102),Z383,Z383⟩,⟨Z1329,(R Z6406 u92 92),Z1329,Z1329⟩,⟨(R Z2239 u108 108),(R (R Z7478 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3528⟩,⟨⟨Z544,Z5242,Z544,Z544⟩,⟨Z1500,Z6800,Z1500,Z1500⟩,⟨Z2475,(R Z7691 u92 92),Z2475,Z2475⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4356 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),Z5632,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,Z7095,Z1821,Z1821⟩,(R Z2757 u56 56)⟩,⟨⟨Z264,Z4774,Z264,Z264⟩,⟨Z1147,Z6066,Z1147,Z1147⟩,⟨Z2045,(R (R Z7414 u16 16) u80 80),Z2045,Z2045⟩,Z3264⟩,⟨⟨(R u65 Z434 65),Z5014,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R Z6510 u92 92),Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R Z7516 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3589⟩,⟨⟨Z563,Z5298,Z563,Z563⟩,⟨(R u93 Z1534 93),Z6824,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z7733,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4498 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z994 20),(R (R Z5694 u56 56) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1845,(R (R Z7188 u16 16) u80 80),Z1845,Z1845⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z299 u102 102),(R (R Z4834 u56 56) u120 120),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1203,Z6154,Z1203,Z1203⟩,⟨Z2136,(R (R Z7433 u16 16) u80 80),Z2136,Z2136⟩,Z3337⟩,⟨⟨Z483,(R Z5102 u87 87),Z483,Z483⟩,⟨(R Z1409 u92 92),Z6674,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2331 45),Z7577,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3639⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5448,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1624,Z6855,Z1624,Z1624⟩,(R u49 Z2527 49),(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7238 u92 92),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4906,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u29 Z1266 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2188 u108 108),(R (R Z7452 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3452⟩,⟨⟨Z506,(R (R Z5153 u56 56) u120 120),Z506,Z506⟩,⟨(R u29 Z1473 29),Z6778,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z7635 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3725⟩,⟨⟨(R Z719 u80 80),(R (R Z5495 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6942 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2576 49),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5567 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1770 39),(R (R Z7070 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨(R u1 Z195 1),Z4745,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,Z6014,Z1122,Z1122⟩,⟨(R u39 Z1998 39),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u62 Z3175 62)⟩,⟨⟨Z391,Z4984,Z391,Z391⟩,⟨Z1343,Z6434,Z1343,Z1343⟩,⟨(R u44 Z2246 44),(R (R Z7484 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3538⟩,⟨⟨Z548,(R (R Z5254 u56 56) u120 120),Z548,Z548⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6806,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2485 u80 80),(R Z7699 u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4407 u56 56) u87 87) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z953,(R (R Z5643 u56 56) u120 120),Z953,Z953⟩,⟨(R u44 Z1826 44),Z7106,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,⟨⟨Z275,(R Z4799 u87 87),Z275,Z275⟩,⟨Z1155,Z6086,Z1155,Z1155⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z7419 u16 16) u80 80),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5038 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z6534,Z1381,Z1381⟩,⟨(R u109 Z2314 109),Z7526,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3595⟩,⟨⟨Z568,(R Z5420 u87 87),Z568,Z568⟩,⟨(R u29 Z1555 29),(R Z6830 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z7743,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4531,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z998 20),(R (R Z5713 u56 56) u120 120),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1851,(R (R Z7193 u16 16) u80 80),Z1851,Z1851⟩,(R u124 Z2986 124)⟩,⟨⟨(R u39 Z310 39),Z4849,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1209,Z6198,Z1209,Z1209⟩,⟨(R u44 Z2151 44),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3373⟩,⟨⟨Z491,Z5117,Z491,Z491⟩,⟨(R u20 Z1415 20),Z6734,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7582 u92 92),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3647⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5459,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1630 u16 16),(R (R Z6886 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2532 49),(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4660 u56 56) u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1077 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1930,(R (R (R Z7296 u16 16) u80 80) u92 92),Z1930,Z1930⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨Z357,(R Z4912 u102 102),Z357,Z357⟩,⟨(R u93 Z1292 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2194 44),(R (R Z7458 u16 16) u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3458⟩,⟨⟨Z510,(R (R Z5174 u56 56) u120 120),Z510,Z510⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),(R Z7641 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3732⟩,⟨⟨Z724,(R (R (R Z5517 u56 56) u87 87) u120 120),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6974,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2586 49),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4314 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z5593,Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z7074 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z233 65),Z4755,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,Z6030,Z1134,Z1134⟩,⟨Z2030,(R (R Z7406 u16 16) u80 80),Z2030,Z2030⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R Z400 u80 80),Z4996,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1355 u92 92),Z6458,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2253 44),(R Z7490 u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3563⟩,⟨⟨Z555,Z5262,Z555,Z555⟩,⟨(R u29 Z1508 29),Z6813,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),(R Z7707 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4453 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z5658,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1830,(R Z7122 u92 92),Z1830,Z1830⟩,(R u49 Z2895 49)⟩,⟨⟨Z285,(R (R Z4809 u56 56) u120 120),Z285,Z285⟩,⟨Z1169,Z6114,Z1169,Z1169⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z7423 u16 16) u80 80) u92 92),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3319⟩,⟨⟨Z466,Z5062,Z466,Z466⟩,⟨Z1385,Z6554,Z1385,Z1385⟩,⟨(R u109 Z2319 109),Z7552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3616⟩,⟨⟨(R u44 Z575 44),(R Z5426 u87 87),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1567 29),(R Z6836 u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z7845,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1002 20),(R (R Z5734 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1860,(R (R Z7200 u16 16) u80 80),Z1860,Z1860⟩,Z2999⟩,⟨⟨Z321,(R (R Z4855 u56 56) u120 120),Z321,Z321⟩,⟨(R u20 Z1218 20),(R (R Z6294 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2170,(R (R (R Z7443 u16 16) u80 80) u92 92),Z2170,Z2170⟩,Z3395⟩,⟨⟨Z498,(R (R Z5123 u56 56) u120 120),Z498,Z498⟩,⟨(R u20 Z1421 20),(R (R Z6749 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7599,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3677⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5467,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1647,(R (R Z6932 u16 16) u80 80),Z1647,Z1647⟩,(R u113 Z2552 113),Z4055⟩⟩,⟨⟨⟨Z174,(R (R Z4693 u56 56) u120 120),Z174,Z174⟩,⟨Z1099,Z5962,Z1099,Z1099⟩,⟨Z1937,(R Z7309 u92 92),Z1937,Z1937⟩,(R u127 Z3044 127)⟩,⟨⟨Z365,Z4932,Z365,Z365⟩,⟨Z1311,Z6354,Z1311,Z1311⟩,⟨(R u44 Z2199 44),(R (R Z7463 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3464⟩,⟨⟨Z519,Z5217,Z519,Z519⟩,⟨(R u93 Z1487 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z7652,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3738⟩,⟨⟨(R Z748 u16 16),(R Z5527 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1723,(R Z6991 u92 92),Z1723,Z1723⟩,(R u113 Z2602 113),(R Z4155 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4172,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z773 u80 80),(R (R (R Z5538 u56 56) u87 87) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1753,Z7037,Z1753,Z1753⟩,(R u113 Z2613 113)⟩,⟨⟨Z185,Z4734,Z185,Z185⟩,⟨Z1114,Z5982,Z1114,Z1114⟩,⟨Z1946,(R Z7345 u92 92),Z1946,Z1946⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z378 u16 16),(R Z4957 u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1323,Z6382,Z1323,Z1323⟩,⟨(R Z2236 u108 108),(R (R Z7475 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3496⟩,⟨⟨Z541,(R (R (R Z5231 u56 56) u87 87) u120 120),Z541,Z541⟩,⟨(R u93 Z1494 93),Z6793,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2452 44),Z7675,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z5610,Z927,Z927⟩,⟨Z1818,(R Z7084 u92 92),Z1818,Z1818⟩,(R u62 Z2742 62)⟩,⟨⟨Z261,(R (R Z4764 u56 56) u120 120),Z261,Z261⟩,⟨Z1144,Z6054,Z1144,Z1144⟩,⟨(R u39 Z2037 39),(R (R Z7411 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z405 u80 80),Z5005,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1360,(R Z6494 u92 92),Z1360,Z1360⟩,⟨(R (R u44 Z2266 44) u60 60),Z7506,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3574⟩,⟨⟨Z560,(R Z5280 u102 102),Z560,Z560⟩,⟨(R u93 Z1529 93),Z6820,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R Z7724 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4486,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z991 20),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u44 Z1835 44),(R (R Z7173 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4822 u56 56) u87 87) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1174,Z6134,Z1174,Z1174⟩,⟨(R u109 Z2121 109),(R (R Z7429 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3328⟩,⟨⟨Z476,Z5095,Z476,Z476⟩,⟨Z1406,Z6610,Z1406,Z1406⟩,⟨(R (R u109 Z2328 109) u125 125),Z7570,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3633⟩,⟨⟨Z593,Z5444,Z593,Z593⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6847,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2523 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4600 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1007 20),(R (R Z5770 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1868 u108 108),Z7221,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z4885 u56 56) u120 120),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z6306 u16 16) u80 80) u92 92),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R Z2184 u108 108),(R (R Z7449 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3430⟩,⟨⟨Z503,Z5142,Z503,Z503⟩,⟨(R u29 Z1468 29),(R Z6768 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z7626,Z2382,Z2382⟩,Z3688⟩,⟨⟨Z696,Z5488,Z696,Z696⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z6938 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2557 113),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5554 u87 87) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z7067,Z1762,Z1762⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z191 u84 84),Z4739,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1119,Z5998,Z1119,Z1119⟩,⟨(R u39 Z1984 39),Z7364,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z385,(R Z4973 u87 87),Z385,Z385⟩,⟨Z1330,Z6410,Z1330,Z1330⟩,⟨(R Z2240 u108 108),(R (R Z7479 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3531⟩,⟨⟨Z545,(R (R Z5243 u56 56) u120 120),Z545,Z545⟩,⟨(R u29 Z1501 29),Z6801,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2482 u108 108),(R Z7692 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4387 u87 87) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z933 u84 84),Z5633,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,(R Z7096 u92 92),Z1822,Z1822⟩,(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,⟨⟨Z267,(R Z4775 u102 102),Z267,Z267⟩,⟨Z1149,Z6070,Z1149,Z1149⟩,⟨Z2048,(R (R Z7415 u16 16) u80 80),Z2048,Z2048⟩,(R u62 Z3280 62)⟩,⟨⟨(R u65 Z440 65),(R (R Z5017 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z6518 u92 92),Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R Z7517 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3591⟩,⟨⟨Z564,(R (R Z5299 u56 56) u120 120),Z564,Z564⟩,⟨(R Z1552 u126 126),Z6826,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2510 113),Z7735,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4499 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z995 20),(R (R Z5698 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1847,(R (R Z7190 u16 16) u80 80),Z1847,Z1847⟩,(R Z2970 u60 60)⟩,⟨⟨Z300,Z4838,Z300,Z300⟩,⟨Z1204,(R (R Z6173 u16 16) u80 80),Z1204,Z1204⟩,⟨(R u44 Z2138 44),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3339⟩,⟨⟨Z486,(R Z5103 u87 87),Z486,Z486⟩,⟨(R Z1410 u92 92),(R (R Z6716 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7578 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3641⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5450 u56 56) u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1627 u16 16),Z6857,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2528 49),Z4024⟩⟩,⟨⟨⟨Z139,Z4656,Z139,Z139⟩,⟨(R u29 Z1044 29),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R Z7239 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z353,(R Z4907 u87 87),Z353,Z353⟩,⟨(R u93 Z1281 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R (R Z7453 u16 16) u80 80),Z2189,Z2189⟩,Z3454⟩,⟨⟨Z507,(R Z5159 u102 102),Z507,Z507⟩,⟨(R u29 Z1474 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7637 u92 92),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3726⟩,⟨⟨(R Z720 u80 80),(R (R Z5499 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6944 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2577 49),(R (R Z4106 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R (R Z7071 u16 16) u80 80) u92 92),Z1789,Z1789⟩,(R u124 Z2662 124)⟩,⟨⟨(R u65 Z221 65),(R (R Z4747 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1125,Z6018,Z1125,Z1125⟩,⟨(R u39 Z1999 39),(R (R Z7402 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z392,(R (R Z4987 u56 56) u120 120),Z392,Z392⟩,⟨Z1350,(R Z6449 u92 92),Z1350,Z1350⟩,⟨(R u44 Z2247 44),(R (R Z7486 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3540⟩,⟨⟨Z550,Z5258,Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z6807 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7700 u92 92),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4431,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z5654 u102 102),Z954,Z954⟩,⟨(R u44 Z1827 44),(R Z7107 u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,⟨⟨Z276,Z4802,Z276,Z276⟩,⟨Z1158,Z6098,Z1158,Z1158⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z7420 u16 16) u80 80),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,(R u124 Z3309 124)⟩,⟨⟨Z455,Z5042,Z455,Z455⟩,⟨Z1382,Z6538,Z1382,Z1382⟩,⟨(R u109 Z2315 109),Z7530,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩,⟨⟨(R u44 Z569 44),(R (R Z5422 u87 87) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1556 29),(R Z6831 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),Z7770,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4538 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z999 20),(R Z5718 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1854,(R (R Z7194 u16 16) u80 80),Z1854,Z1854⟩,(R u124 Z2987 124)⟩,⟨⟨(R u39 Z315 39),(R Z4850 u102 102),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u20 Z1212 20),Z6202,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u44 Z2152 44),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3375⟩,⟨⟨Z492,Z5120,Z492,Z492⟩,⟨Z1416,Z6735,Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R Z7583 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5460 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1631 u16 16),Z6893,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u113 Z2549 113),(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4678 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1091 u87 87),(R (R Z5853 u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1931,(R (R Z7298 u16 16) u80 80),Z1931,Z1931⟩,(R u124 Z3033 124)⟩,⟨⟨Z359,(R (R Z4917 u56 56) u120 120),Z359,Z359⟩,⟨(R u93 Z1293 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2196 44),(R (R Z7459 u16 16) u80 80),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3460⟩,⟨⟨Z511,Z5178,Z511,Z511⟩,⟨(R u93 Z1484 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7643,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3733⟩,⟨⟨(R Z745 u16 16),(R (R Z5523 u87 87) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6976,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2589 49),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4316 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z894 20),(R (R Z5594 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1813 u103 103),(R (R Z7076 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z244,Z4756,Z244,Z244⟩,⟨Z1136,Z6034,Z1136,Z1136⟩,⟨(R u39 Z2031 39),(R (R Z7407 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z401 u80 80),Z4997,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1356 u92 92),Z6462,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2255 44),Z7492,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3564⟩,⟨⟨Z556,(R (R Z5264 u56 56) u120 120),Z556,Z556⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6815,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2494 49),(R Z7709 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4454 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5659 u56 56) u120 120),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1831,Z7142,Z1831,Z1831⟩,(R u49 Z2902 49)⟩,⟨⟨Z287,(R Z4815 u87 87),Z287,Z287⟩,⟨Z1170,Z6118,Z1170,Z1170⟩,⟨Z2083,(R (R Z7424 u16 16) u80 80),Z2083,Z2083⟩,Z3320⟩,⟨⟨Z470,Z5068,Z470,Z470⟩,⟨Z1386,Z6570,Z1386,Z1386⟩,⟨(R u109 Z2321 109),Z7556,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3617⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1580 93),(R Z6838 u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2518 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4575 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1003 20),(R (R Z5739 u56 56) u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1863,(R (R Z7201 u16 16) u80 80),Z1863,Z1863⟩,Z3015⟩,⟨⟨Z328,Z4861,Z328,Z328⟩,⟨Z1241,(R (R Z6297 u16 16) u80 80),Z1241,Z1241⟩,⟨Z2171,(R (R Z7444 u16 16) u80 80),Z2171,Z2171⟩,Z3397⟩,⟨⟨Z499,Z5127,Z499,Z499⟩,⟨(R u20 Z1424 20),Z6751,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2356 109),Z7607,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3680⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5469 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6934 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2553 113),Z4070⟩⟩,⟨⟨⟨Z176,(R (R Z4694 u56 56) u120 120),Z176,Z176⟩,⟨Z1105,Z5966,Z1105,Z1105⟩,⟨Z1938,(R Z7321 u92 92),Z1938,Z1938⟩,Z3045⟩,⟨⟨Z366,(R (R Z4933 u56 56) u120 120),Z366,Z366⟩,⟨Z1316,(R Z6358 u92 92),Z1316,Z1316⟩,⟨Z2215,(R (R Z7464 u16 16) u80 80),Z2215,Z2215⟩,Z3465⟩,⟨⟨Z522,(R (R Z5218 u56 56) u120 120),Z522,Z522⟩,⟨(R u93 Z1489 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7654,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3739⟩,⟨⟨Z750,(R (R (R Z5528 u56 56) u87 87) u120 120),Z750,Z750⟩,⟨Z1733,Z7011,Z1733,Z1733⟩,(R u113 Z2603 113),(R Z4156 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4174 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z774 u80 80),(R (R Z5542 u87 87) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1759 u102 102),(R (R Z7038 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z188 u84 84),Z4736,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1116,(R Z5986 u92 92),Z1116,Z1116⟩,⟨Z1948,(R Z7348 u92 92),Z1948,Z1948⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z380,(R (R Z4962 u56 56) u120 120),Z380,Z380⟩,⟨Z1327,Z6386,Z1327,Z1327⟩,⟨(R Z2237 u108 108),(R (R Z7476 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3506⟩,⟨⟨Z542,Z5236,Z542,Z542⟩,⟨(R u93 Z1496 93),Z6794,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2459 u16 16),Z7676,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4354 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z930 u84 84),(R (R Z5613 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,Z7090,Z1819,Z1819⟩,(R u62 Z2743 62)⟩,⟨⟨Z262,Z4772,Z262,Z262⟩,⟨Z1145,(R Z6058 u92 92),Z1145,Z1145⟩,⟨(R u39 Z2039 39),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u1 Z408 1),Z5007,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R Z6498 u92 92),Z1362,Z1362⟩,⟨(R (R u44 Z2267 44) u60 60),Z7507,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3575⟩,⟨⟨Z561,(R (R (R Z5281 u56 56) u102 102) u120 120),Z561,Z561⟩,⟨(R u93 Z1531 93),Z6821,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z7726 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z992 20),(R (R Z5689 u56 56) u120 120),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u44 Z1836 44),Z7176,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z297 u102 102),Z4827,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1201,Z6138,Z1201,Z1201⟩,⟨(R u109 Z2122 109),(R (R Z7430 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3333⟩,⟨⟨Z478,Z5096,Z478,Z478⟩,⟨(R Z1407 u92 92),Z6614,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2329,Z7572,Z2329,Z2329⟩,Z3635⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5445 u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6848,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2524 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1008 20),(R (R Z5775 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1869 u108 108),(R Z7227 u92 92),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R (R Z4890 u56 56) u120 120),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1254,(R (R Z6309 u16 16) u80 80),Z1254,Z1254⟩,⟨(R Z2185 u108 108),(R (R Z7450 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3433⟩,⟨⟨Z504,(R (R Z5144 u56 56) u120 120),Z504,Z504⟩,⟨(R u29 Z1469 29),Z6771,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),(R Z7633 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3710⟩,⟨⟨Z714,Z5489,Z714,Z714⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z6940 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2558 113),(R Z4087 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4215,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z5555 u56 56) u87 87) u102 102) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1763 u102 102),(R (R Z7068 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2626⟩,⟨⟨(R Z192 u84 84),Z4741,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1120,Z6006,Z1120,Z1120⟩,⟨(R u39 Z1987 39),(R (R Z7398 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z386,(R (R (R Z4975 u56 56) u87 87) u120 120),Z386,Z386⟩,⟨Z1333,Z6414,Z1333,Z1333⟩,⟨(R u44 Z2243 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3533⟩,⟨⟨Z546,(R Z5249 u102 102),Z546,Z546⟩,⟨(R u29 Z1502 29),Z6803,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7694 u92 92),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4405 u56 56) u87 87) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,(R (R Z5634 u56 56) u120 120),Z936,Z936⟩,⟨(R u44 Z1823 44),Z7102,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z269,Z4777,Z269,Z269⟩,⟨Z1151,Z6078,Z1151,Z1151⟩,⟨Z2074,(R (R Z7417 u16 16) u80 80),Z2074,Z2074⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5025 u56 56) u102 102) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R Z6522 u92 92),Z1375,Z1375⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7519 u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3593⟩,⟨⟨Z565,(R (R Z5303 u56 56) u120 120),Z565,Z565⟩,⟨Z1553,Z6827,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z7738,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4500 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z996 20),(R Z5708 u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1848,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1848,Z1848⟩,(R u124 Z2975 124)⟩,⟨⟨Z308,Z4842,Z308,Z308⟩,⟨(R u20 Z1206 20),(R (R Z6174 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u44 Z2140 44),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3352⟩,⟨⟨Z488,(R Z5110 u87 87),Z488,Z488⟩,⟨(R Z1411 u92 92),Z6726,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2333 45),(R Z7579 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3642⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5457,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1628,Z6869,Z1628,Z1628⟩,(R u49 Z2529 49),Z4028⟩⟩,⟨⟨⟨Z141,(R (R Z4658 u56 56) u120 120),Z141,Z141⟩,⟨(R u29 Z1057 29),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z7242 u92 92),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨Z354,Z4908,Z354,Z354⟩,⟨(R u93 Z1286 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2191 44),(R (R Z7455 u16 16) u80 80),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3455⟩,⟨⟨Z508,(R (R (R Z5161 u56 56) u102 102) u120 120),Z508,Z508⟩,⟨(R u29 Z1477 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),(R Z7638 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3729⟩,⟨⟨(R Z721 u80 80),(R (R Z5512 u87 87) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6954,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2578 49),(R (R Z4107 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4238 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,(R (R Z7072 u16 16) u80 80),Z1799,Z1799⟩,(R u124 Z2668 124)⟩,⟨⟨(R u65 Z227 65),Z4751,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,Z6022,Z1132,Z1132⟩,⟨(R u39 Z2001 39),(R (R Z7403 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z395,Z4992,Z395,Z395⟩,⟨Z1353,(R Z6450 u92 92),Z1353,Z1353⟩,⟨(R u44 Z2249 44),(R (R Z7488 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3542⟩,⟨⟨Z551,(R Z5259 u102 102),Z551,Z551⟩,⟨(R u29 Z1506 29),Z6810,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7702 u92 92),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4447,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z962,Z5656,Z962,Z962⟩,⟨Z1828,Z7112,Z1828,Z1828⟩,Z2787⟩,⟨⟨Z281,(R Z4804 u102 102),Z281,Z281⟩,⟨Z1160,Z6102,Z1160,Z1160⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z7421 u16 16) u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,Z3317⟩,⟨⟨Z459,(R (R Z5043 u56 56) u120 120),Z459,Z459⟩,⟨Z1383,Z6546,Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z7533,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3614⟩,⟨⟨Z573,(R Z5424 u87 87),Z573,Z573⟩,⟨(R u29 Z1564 29),(R Z6833 u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z7784,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4539 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1000 20),(R Z5720 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1856,(R (R Z7196 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z2988 124)⟩,⟨⟨Z317,Z4852,Z317,Z317⟩,⟨(R u20 Z1213 20),Z6210,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2156,(R (R (R Z7441 u16 16) u80 80) u92 92),Z2156,Z2156⟩,Z3384⟩,⟨⟨Z496,Z5121,Z496,Z496⟩,⟨(R u20 Z1418 20),(R Z6737 u92 92),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7587 u92 92),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3671⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5464 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1632 u16 16),Z6900,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2550 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R Z4679 u56 56) u120 120),Z163,Z163⟩,⟨Z1095,Z5954,Z1095,Z1095⟩,⟨Z1934,(R (R Z7299 u16 16) u80 80),Z1934,Z1934⟩,(R u124 Z3034 124)⟩,⟨⟨Z360,Z4924,Z360,Z360⟩,⟨Z1304,(R (R Z6345 u16 16) u80 80),Z1304,Z1304⟩,⟨(R u44 Z2197 44),(R (R Z7460 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3462⟩,⟨⟨Z512,(R (R Z5179 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z7644,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3735⟩,⟨⟨(R Z746 u16 16),(R Z5525 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6987 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2590 49),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4334 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z897 20),Z5602,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1814 u103 103),(R (R Z7077 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2719 113)⟩,⟨⟨Z247,Z4757,Z247,Z247⟩,⟨Z1140,(R (R Z6042 u16 16) u80 80),Z1140,Z1140⟩,⟨(R u39 Z2032 39),(R (R Z7408 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u127 Z3246 127)⟩,⟨⟨Z402,(R (R Z4998 u56 56) u120 120),Z402,Z402⟩,⟨(R Z1357 u92 92),Z6470,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2257 44),Z7495,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3566⟩,⟨⟨Z557,(R Z5268 u102 102),Z557,Z557⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6817,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2496 49),(R Z7711 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4455 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z986 u84 84),(R (R Z5668 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u44 Z1832 44),Z7147,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z290,(R (R Z4817 u87 87) u102 102),Z290,Z290⟩,⟨Z1171,Z6122,Z1171,Z1171⟩,⟨(R u45 Z2084 45),(R (R Z7425 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3323⟩,⟨⟨Z471,(R (R Z5069 u56 56) u120 120),Z471,Z471⟩,⟨Z1400,Z6578,Z1400,Z1400⟩,⟨(R u109 Z2322 109),Z7560,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3618⟩,⟨⟨(R u44 Z581 44),(R Z5434 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1582 93),Z6839,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2519 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4576 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1004 20),(R (R Z5743 u56 56) u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1865 u108 108),(R Z7216 u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3019⟩,⟨⟨Z331,(R (R Z4864 u56 56) u120 120),Z331,Z331⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z6298 u16 16) u80 80),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2179,(R (R Z7445 u16 16) u80 80),Z2179,Z2179⟩,Z3412⟩,⟨⟨Z500,Z5133,Z500,Z500⟩,⟨Z1425,Z6752,Z1425,Z1425⟩,⟨(R u109 Z2359 109),Z7618,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3682⟩,⟨⟨Z671,(R Z5474 u102 102),Z671,Z671⟩,⟨(R Z1654 u92 92),(R (R (R Z6935 u16 16) u80 80) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2554 113),Z4074⟩⟩,⟨⟨⟨Z178,(R (R Z4695 u56 56) u120 120),Z178,Z178⟩,⟨Z1107,(R (R Z5970 u16 16) u80 80),Z1107,Z1107⟩,⟨Z1940,(R Z7332 u92 92),Z1940,Z1940⟩,(R u124 Z3079 124)⟩,⟨⟨Z369,(R Z4952 u87 87),Z369,Z369⟩,⟨Z1317,Z6362,Z1317,Z1317⟩,⟨Z2230,(R (R Z7466 u16 16) u80 80),Z2230,Z2230⟩,Z3467⟩,⟨⟨Z531,(R Z5224 u87 87),Z531,Z531⟩,⟨(R u93 Z1490 93),(R (R Z6789 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z7661,Z2435,Z2435⟩,Z3741⟩,⟨⟨Z767,(R Z5535 u87 87),Z767,Z767⟩,⟨Z1734,Z7012,Z1734,Z1734⟩,(R u113 Z2604 113),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4175 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R (R (R Z5547 u56 56) u87 87) u120 120),Z776,Z776⟩,⟨(R Z1760 u102 102),(R Z7042 u92 92),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u113 Z2615 113)⟩,⟨⟨Z189,(R Z4737 u87 87),Z189,Z189⟩,⟨Z1117,Z5990,Z1117,Z1117⟩,⟨Z1949,(R Z7349 u92 92),Z1949,Z1949⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z382,(R Z4967 u87 87),Z382,Z382⟩,⟨Z1328,Z6402,Z1328,Z1328⟩,⟨(R Z2238 u108 108),(R (R Z7477 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3527⟩,⟨⟨Z543,(R Z5238 u102 102),Z543,Z543⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6795 u92 92),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2469,(R Z7688 u92 92),Z2469,Z2469⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4355 u56 56) u120 120),Z35,Z35⟩,⟨(R Z931 u84 84),(R (R (R Z5621 u56 56) u102 102) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1820 44),Z7094,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u62 Z2754 62)⟩,⟨⟨Z263,Z4773,Z263,Z263⟩,⟨Z1146,Z6062,Z1146,Z1146⟩,⟨Z2041,(R (R Z7413 u16 16) u80 80),Z2041,Z2041⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5008 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,(R Z6502 u92 92),Z1363,Z1363⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7513 u92 92),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3577⟩,⟨⟨Z562,(R (R Z5294 u56 56) u120 120),Z562,Z562⟩,⟨(R u93 Z1532 93),Z6823,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z7731 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4496,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z993 20),Z5693,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u44 Z1838 44),(R Z7177 u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2946⟩,⟨⟨(R Z298 u102 102),Z4831,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1202 20),Z6146,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2133,(R (R Z7432 u16 16) u80 80),Z2133,Z2133⟩,Z3335⟩,⟨⟨Z480,(R (R Z5098 u56 56) u120 120),Z480,Z480⟩,⟨(R Z1408 u92 92),Z6654,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2330 45),Z7573,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3637⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5447,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1606,Z6850,Z1606,Z1606⟩,(R u49 Z2525 49),(R Z4013 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1009 20),(R (R Z5779 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1870 u108 108),Z7230,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R (R Z4894 u56 56) u120 120),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2186 u108 108),(R (R Z7451 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3451⟩,⟨⟨Z505,Z5150,Z505,Z505⟩,⟨(R u29 Z1470 29),Z6776,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7634 u92 92),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3719⟩,⟨⟨(R Z718 u80 80),(R (R Z5490 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6941 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2575,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4226,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5566 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R Z7069 u16 16) u80 80),Z1765,Z1765⟩,Z2628⟩,⟨⟨(R Z193 u84 84),Z4744,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1121,Z6010,Z1121,Z1121⟩,⟨(R u39 Z1996 39),(R (R Z7399 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u62 Z3169 62)⟩,⟨⟨Z389,Z4981,Z389,Z389⟩,⟨Z1341,Z6430,Z1341,Z1341⟩,⟨(R u44 Z2244 44),(R (R Z7482 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3536⟩,⟨⟨Z547,Z5253,Z547,Z547⟩,⟨(R u29 Z1503 29),Z6805,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7696 u92 92),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4406 u56 56) u87 87) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),(R (R Z5639 u56 56) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1824,Z7104,Z1824,Z1824⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z270,(R (R Z4780 u56 56) u120 120),Z270,Z270⟩,⟨Z1154,Z6082,Z1154,Z1154⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z7418 u16 16) u80 80),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R u65 Z446 65),Z5036,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R Z6530 u92 92),Z1380,Z1380⟩,⟨(R u109 Z2313 109),Z7522,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3594⟩,⟨⟨Z567,(R Z5419 u87 87),Z567,Z567⟩,⟨(R u29 Z1554 29),(R Z6829 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z7742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4527,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z997 20),Z5710,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1850,(R (R Z7192 u16 16) u80 80),Z1850,Z1850⟩,(R u124 Z2976 124)⟩,⟨⟨(R u39 Z309 39),(R (R Z4845 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u20 Z1207 20),Z6182,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u44 Z2150 44),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3355⟩,⟨⟨Z489,(R (R (R Z5111 u56 56) u87 87) u120 120),Z489,Z489⟩,⟨Z1414,(R (R Z6733 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u45 Z2334 45),(R Z7580 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3644⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5458,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1629 u16 16),Z6873,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2530 49),Z4032⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4659 u56 56) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1076 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1927,(R (R Z7294 u16 16) u80 80),Z1927,Z1927⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨Z356,Z4911,Z356,Z356⟩,⟨(R u93 Z1287 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2193 44),(R (R Z7456 u16 16) u80 80),(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3456⟩,⟨⟨Z509,Z5173,Z509,Z509⟩,⟨(R u29 Z1480 29),(R (R Z6781 u16 16) u80 80),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7639 u92 92),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3730⟩,⟨⟨Z722,(R Z5516 u87 87),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6963,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2579 49),(R (R Z4108 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4239 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,(R (R Z7073 u16 16) u80 80),Z1800,Z1800⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R u65 Z232 65),(R Z4754 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z6026,Z1133,Z1133⟩,⟨(R u39 Z2002 39),(R (R Z7405 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z398,Z4995,Z398,Z398⟩,⟨(R Z1354 u92 92),Z6454,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2251 44),Z7489,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3543⟩,⟨⟨Z554,Z5261,Z554,Z554⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6812,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2492 49),(R Z7704 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z5657,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u44 Z1829 44),(R Z7119 u92 92),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,⟨⟨Z284,Z4806,Z284,Z284⟩,⟨Z1167,(R (R Z6110 u16 16) u80 80),Z1167,Z1167⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7422 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3318⟩,⟨⟨Z460,(R (R Z5047 u56 56) u120 120),Z460,Z460⟩,⟨Z1384,Z6550,Z1384,Z1384⟩,⟨(R u109 Z2318 109),Z7538,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3615⟩,⟨⟨(R u44 Z574 44),(R Z5425 u87 87),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1565 29),(R Z6834 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z7808,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4540 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1001 20),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1857,(R (R Z7199 u16 16) u80 80),Z1857,Z1857⟩,(R Z2997 u126 126)⟩,⟨⟨(R u39 Z320 39),Z4854,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1215,(R (R Z6234 u16 16) u80 80),Z1215,Z1215⟩,⟨Z2161,(R (R (R Z7442 u16 16) u80 80) u92 92),Z2161,Z2161⟩,Z3393⟩,⟨⟨Z497,Z5122,Z497,Z497⟩,⟨Z1419,Z6748,Z1419,Z1419⟩,⟨(R u45 Z2338 45),Z7592,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3675⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5466,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1641,(R (R Z6902 u16 16) u80 80),Z1641,Z1641⟩,(R u113 Z2551 113),Z4050⟩⟩,⟨⟨⟨Z172,(R (R Z4680 u56 56) u120 120),Z172,Z172⟩,⟨Z1098,Z5958,Z1098,Z1098⟩,⟨Z1936,(R (R Z7305 u16 16) u80 80),Z1936,Z1936⟩,(R u124 Z3035 124)⟩,⟨⟨Z363,Z4931,Z363,Z363⟩,⟨Z1307,Z6350,Z1307,Z1307⟩,⟨(R u44 Z2198 44),(R (R Z7462 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3463⟩,⟨⟨Z518,(R (R Z5183 u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1486 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7646,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3737⟩,⟨⟨(R Z747 u16 16),(R Z5526 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,(R Z6989 u92 92),Z1712,Z1712⟩,(R u49 Z2591 49),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4336 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z5603,Z908,Z908⟩,⟨Z1815,(R (R Z7078 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2720 113)⟩,⟨⟨Z255,(R Z4759 u102 102),Z255,Z255⟩,⟨Z1142,Z6046,Z1142,Z1142⟩,⟨(R u39 Z2034 39),(R (R Z7409 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z403 u80 80),Z5002,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1358,Z6474,Z1358,Z1358⟩,⟨(R u44 Z2260 44),Z7496,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3570⟩,⟨⟨Z558,(R (R Z5273 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1527 93),(R Z6818 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R Z7718 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4456 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z988 u87 87),(R Z5673 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u44 Z1833 44),Z7158,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z294,(R Z4819 u87 87),Z294,Z294⟩,⟨Z1172,(R Z6126 u92 92),Z1172,Z1172⟩,⟨(R u109 Z2110 109),(R (R Z7426 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3324⟩,⟨⟨Z472,Z5089,Z472,Z472⟩,⟨Z1402,Z6586,Z1402,Z1402⟩,⟨(R u109 Z2324 109),Z7563,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3619⟩,⟨⟨(R u44 Z585 44),Z5438,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6840,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2521 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4596 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1005 20),(R Z5754 u102 102),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1866 u108 108),Z7217,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R Z347 u87 87),(R Z4869 u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z6301 u16 16) u80 80),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2182,(R (R Z7447 u16 16) u80 80),Z2182,Z2182⟩,Z3413⟩,⟨⟨Z501,(R (R Z5134 u56 56) u120 120),Z501,Z501⟩,⟨(R u20 Z1427 20),(R (R Z6764 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2362 109),Z7622,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3683⟩,⟨⟨(R Z694 u16 16),(R Z5475 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6936 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2555 113),Z4075⟩⟩,⟨⟨⟨Z180,(R (R Z4696 u56 56) u120 120),Z180,Z180⟩,⟨Z1108,Z5974,Z1108,Z1108⟩,⟨Z1943,Z7337,Z1943,Z1943⟩,(R u124 Z3080 124)⟩,⟨⟨Z372,Z4953,Z372,Z372⟩,⟨Z1321,Z6366,Z1321,Z1321⟩,⟨Z2231,(R (R Z7467 u16 16) u80 80),Z2231,Z2231⟩,Z3489⟩,⟨⟨Z536,(R Z5229 u87 87),Z536,Z536⟩,⟨(R u93 Z1491 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2440 44),Z7662,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3756⟩,⟨⟨(R Z771 u80 80),(R Z5536 u87 87),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1735,Z7022,Z1735,Z1735⟩,(R u113 Z2605 113),Z4164⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25299 ok25299)
