import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s23514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (node (lf 10847144907794660253730) (lf 7822338316140471222316) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8707854109071898132620) (lf 7969876220142187741192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1908953)) (node (node (lf 92919001325703) (lf 7527055291976643887128) (lf 92919001325703) (lf 92919001325703)) (node (lf 846771849111306380) (lf 14362329174) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12617969311018801217558) (lf 114360350015526) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3277107)) (node (node (lf 15944596496403) (lf 783712105525526556) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716906541208) (lf 1130493676355878932) (lf 101716906541208) (lf 101716906541208)) (node (lf 1925351) (lf 8560262117887677497380) (lf 1925351) (lf 1925351)) (lf 3342709)) (node (node (lf 101715094462613) (lf 954849988058808350) (lf 101715094462613) (lf 101715094462613)) (node (lf 954875284410613892) (lf 138003205521456) (lf 954875284410613892) (lf 954875284410613892)) (lf 7315497005) (lf 954870333990141982))) (node (node (node (lf 1597579) (lf 954875276826345539) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 117659421818926) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223437) (lf 972854491231944716) (lf 6510223437) (lf 6510223437)) (lf 3260675)) (node (node (lf 11610988683) (lf 10201333784) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260774) (lf 963886874932985940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401685) (lf 114361557975096) (lf 5973401685) (lf 5973401685)) (lf 3391821)) (node (node (lf 117110136283283) (lf 963856087936139292) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056363) (lf 1130522263792844822) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 8560262118987189125158) (lf 6778560549) (lf 6778560549)) (lf 3359103)) (node (node (lf 1302683) (lf 774711501327269928) (lf 1302683) (lf 1302683)) (node (lf 7047012421) (lf 1130534361507938372) (lf 7047012421) (lf 7047012421)) (lf 1958125) (lf 92369916510248))) (node (node (node (lf 10000375941) (lf 6420169582758764707864) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933972369429) (lf 130851414065166) (lf 48933972369429) (lf 48933972369429)) (lf 3277079)) (node (node (lf 2080497675) (lf 6346391615862070296604) (lf 2080497675) (lf 2080497675)) (node (lf 64324987412501) (lf 1130531058946473992) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810643) (lf 130855172161606) (lf 1810643) (lf 1810643)) (lf 3359067)) (node (node (lf 7822230220957885309060) (lf 7527028273677414498334) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992669) (lf 16846094424) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 7305793459875714990136) (lf 7986864231) (lf 7986864231)) (lf 783715955561054232)) (node (node (lf 855771350710796430) (lf 7822338313941447966760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047094281) (lf 1130533263338471512) (lf 7047094281) (lf 7047094281)) (lf 2007157) (lf 963877534184423468))) (node (node (node (lf 9597689991) (lf 7895918115857467949080) (lf 9597689991) (lf 9597689991)) (node (lf 11611234443) (lf 963869282746941492) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 118757322850326) (lf 134705007206597) (lf 134705007206597)) (lf 3260709)) (node (node (lf 114358739894408) (lf 756690505747988508) (lf 114358739894408) (lf 114358739894408)) (node (lf 6936804533563976614036) (lf 1130538755796418572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 23623114840) (lf 747687701318516772) (lf 23623114840) (lf 23623114840)) (lf 3228003)) (node (node (lf 963853893275631750) (lf 7822203200455068467230) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 565315) (lf 1130537657895387172) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8560262136579375169606) (lf 1908841) (lf 1908841)) (lf 10940022812)) (node (node (lf 88255274378863047984037892) (lf 7527082324569524437036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551661581) (lf 108860778528776) (lf 59928551661581) (lf 59928551661581)) (lf 13798732086116386390102) (lf 918841538447507508)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 954857685445673004) (lf 96218610196615) (lf 96218610196615)) (node (lf 7449747527) (lf 8560181037701221892104) (lf 7449747527) (lf 7449747527)) (lf 1108019664322756792)) (node (node (lf 11342651529) (lf 783709906502271000) (lf 11342651529) (lf 11342651529)) (node (lf 8707709974640019669132) (lf 112156629106752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311441649815) (lf 135251071254566) (lf 119311441649815) (lf 119311441649815)) (lf 3359035)) (node (node (lf 29139004497941) (lf 7822230220953321111580) (lf 29139004497941) (lf 29139004497941)) (node (lf 516123) (lf 1130512368053829652) (lf 516123) (lf 516123)) (node (lf 1925283) (lf 882796790993518630) (lf 1925283) (lf 1925283)) (lf 3277175)) (node (node (lf 101715094446217) (lf 7822338308443889827870) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630279) (lf 1130512370469748792) (lf 1630279) (lf 1630279)) (lf 130307900154029) (lf 774711505823563816))) (node (node (node (lf 1409359877) (lf 112156629106755) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 954858784151830574) (lf 57728185999399) (lf 57728185999399)) (node (lf 7718215763) (lf 7969930265536739541004) (lf 7718215763) (lf 7718215763)) (lf 3416479)) (node (node (lf 10537246853) (lf 963853888912883736) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 1130480481410842632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401625) (lf 108864805060676) (lf 5973401625) (lf 5973401625)) (lf 3408207)) (node (node (lf 99516071190661) (lf 918820092333621276) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575925) (lf 1130538756467507222) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 1044936275599491120) (lf 15638241445) (lf 15638241445)) (lf 3506559)) (node (node (lf 10478020865789331144716) (lf 783718700582027304) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5436399625) (lf 1130531063107223622) (lf 5436399625) (lf 5436399625)) (lf 1958097) (lf 810742501865848876))) (node (node (node (lf 13221666949) (lf 7526974227183351070744) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 918833285130879028) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327403610133) (lf 972855590743572494) (lf 64327403610133) (lf 64327403610133)) (lf 3391773)) (node (node (lf 11745222795) (lf 711654507326717980) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 1130538755527983112) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 127557308317776) (lf 1827019) (lf 1827019)) (lf 3490139)) (node (node (lf 47830836387863) (lf 6420241643651337650206) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523358271) (lf 16846323828) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 8560226100085774745656) (lf 7986798631) (lf 7986798631)) (lf 10201096216)) (node (node (lf 8191210140077751713934) (lf 954855486422417448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663051) (lf 1130534363923857512) (lf 1663051) (lf 1663051)) (lf 7852433461) (lf 94566456254508))) (node (node (node (lf 10134610055) (lf 756688306724732952) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 14227767360) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 11006246948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211559)) (node (node (lf 13959790728) (lf 94568469331996) (lf 13959790728) (lf 13959790728)) (node (lf 9002857884217955877012) (lf 1130494775464869902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 827459) (lf 8781397866791225835556) (lf 827459) (lf 827459)) (lf 3178857)) (node (node (lf 13745439023113) (lf 810734798640676894) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 1130511269750145062) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 9002983999846767853648) (lf 15638257833) (lf 15638257833)) (lf 954852741669879836)) (node (node (lf 125905692598437) (lf 810742499382820908) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124496039062568972) (lf 7231871349203642138632) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 135805928259798) (lf 98962489376803)))) (node (node (node (node (lf 1335429) (lf 112155286855744) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487970) (lf 94566456492076) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7449665551) (lf 90169349013516) (lf 7449665551) (lf 7449665551)) (lf 25502318652)) (node (node (lf 13624254603) (lf 7822230218754297856024) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060971) (lf 116556688949312) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798002144061571270) (lf 13959299120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375425)) (node (node (lf 46731190509573) (lf 10469507100) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548459) (lf 1130538756333289492) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 1098969576328527910) (lf 7315726437) (lf 7315726437)) (lf 3219847)) (node (node (lf 972861642219094152) (lf 954849988864278558) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 127008023044231) (lf 1130537659237564472) (lf 127008023044231) (lf 127008023044231)) (lf 1067481769849749676) (lf 878297596123529256))) (node (node (node (lf 2483134469) (lf 963886881576763476) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 7822338317239982850094) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430150867) (lf 90169483231246) (lf 14430150867) (lf 14430150867)) (lf 3547567)) (node (node (lf 13758603405) (lf 7896125281440327368728) (lf 13758603405) (lf 13758603405)) (node (lf 35737416605737) (lf 1130493675550572552) (lf 35737416605737) (lf 35737416605737)) (node (lf 14564384981) (lf 129755526299716) (lf 14564384981) (lf 14564384981)) (lf 3342675)) (node (node (lf 117108525670533) (lf 963856088607408156) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 393243) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 972886377069330480) (lf 16443547845) (lf 16443547845)) (lf 13087014947)) (node (node (lf 990878240020267148) (lf 810740298346299432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973352517) (lf 1130538759688732742) (lf 5973352517) (lf 5973352517)) (lf 1908945) (lf 13087637548))) (node (node (node (lf 1006706695) (lf 6198817661073102192664) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468516) (lf 98964502741044) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12544308436063486623764) (lf 107762072190996) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3522845)) (node (node (lf 96217938911371) (lf 711654509474201628) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 1130511268005314572) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056395) (lf 127557845188696) (lf 2056395) (lf 2056395)) (lf 3408225)) (node (node (lf 118207768879251) (lf 7527046288075924013086) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226783) (lf 137999715532836) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 8560181070686570725444) (lf 15638257863) (lf 15638257863)) (lf 954852741401444376)) (node (node (lf 417827) (lf 95669054717996) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 1130538762373087342) (lf 15772262603) (lf 15772262603)) (lf 134706483601589) (lf 95661806960675))) (node (node (node (lf 13355901063) (lf 94568200896536) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 116561923440716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 114360215797796) (lf 1761367) (lf 1761367)) (lf 3326247)) (node (node (lf 3422740499) (lf 774704904257503260) (lf 3422740499) (lf 3422740499)) (node (lf 35737953542169) (lf 1130512367651176462) (lf 35737953542169) (lf 35737953542169)) (node (lf 843843) (lf 1044925280483147812) (lf 843843) (lf 843843)) (lf 3195245)) (node (node (lf 48929945346057) (lf 810734800788160542) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 1130531060959739942) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 810734798842003486)) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301381) (lf 936823494652854280) (lf 121510062301381) (lf 121510062301381)) (lf 2023641) (lf 1335360)))) (node (node (node (node (lf 1335431) (lf 117653516058659) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 810743596881182766) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 127552744914956) (lf 1712209) (lf 1712209)) (lf 210015244697662)) (node (node (lf 42333143932933) (lf 10201071640) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 954875277631717452) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061472918) (lf 15972810800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 99516071190675) (lf 10469769244) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056383) (lf 1130504671606538262) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 8560118003799113007142) (lf 7852630117) (lf 7852630117)) (lf 3441021)) (node (node (lf 972878684850651272) (lf 6641602578033813061672) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1035945575395639430) (lf 1130517868833275972) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8523735087) (lf 107213658521640))) (node (node (node (lf 9463472261) (lf 117660831187030) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 954858786970566702) (lf 57728186064937) (lf 57728186064937)) (node (lf 14430134419) (lf 107761669537806) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 112711552835717) (lf 954846692342661144) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 1130511267736879112) (lf 16308936883) (lf 16308936883)) (node (lf 119311374647448) (lf 114362497499206) (lf 119311374647448) (lf 119311374647448)) (lf 3473749)) (node (node (lf 7822122132367603810436) (lf 6420223629252828135454) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499757) (lf 16845930564) (lf 499757) (lf 499757)) (node (lf 7449944167) (lf 1044953867785797680) (lf 7449944167) (lf 7449944167)) (lf 734173610880778264)) (node (node (lf 1302559) (lf 11275075624) (lf 1302559) (lf 1302559)) (node (lf 5973254153) (lf 1130534362313244752) (lf 5973254153) (lf 5973254153)) (lf 7852679219) (lf 918841537910636588))) (node (node (node (lf 2617368583) (lf 86871619387416) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962452104) (lf 918833288486420532) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121510599237829) (lf 135249863294996) (lf 121510599237829) (lf 121510599237829)) (lf 3490079)) (node (node (lf 14026924173) (lf 6641584557038233780252) (lf 14026924173) (lf 14026924173)) (node (lf 103916265447573) (lf 1130522263121756172) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832738461) (lf 135255500439656) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 118208171532435) (lf 6641611579735509680158) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 1130522264732368932) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911015) (lf 8707836088069808390212) (lf 16040911015) (lf 16040911015)) (lf 83571339714584)) (node (node (lf 1466531) (lf 783720899605282860) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 91268592222216) (lf 59928551710733) (lf 59928551710733)) (lf 134705544077493) (lf 13087703092))) (node (node (node (lf 2751668233) (lf 7895981166252251250712) (lf 2751668233) (lf 2751668233)) (node (lf 90673421238059478307651596) (lf 117661971955796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426915254295) (lf 11140464678) (lf 65426915254295) (lf 65426915254295)) (lf 3178801)) (node (node (lf 12013723795) (lf 7527055294175667142684) (lf 12013723795) (lf 12013723795)) (node (lf 101716973658265) (lf 1130538755930636302) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349)) (lf 3482023)) (node (node (lf 48932092846101) (lf 116558836432926) (lf 48932092846101) (lf 48932092846101)) (node (lf 97926681115943859833552900) (lf 138001057775664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315742797) (lf 107212987432990)) (node (node (lf 8412490009117514285188) (lf 954857684640202796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130305886822541) (lf 7674674271766769500168) (lf 130305886822541) (lf 130305886822541)) (lf 2007225) (lf 13690830915))))) (node (node (node (node (node (lf 548869) (lf 786467) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 7896125292435443646508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854107422429315212) (lf 8560172030501967134728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1908921)) (node (node (lf 10268778629) (lf 7822203197156533583896) (lf 10268778629) (lf 10268778629)) (node (lf 1062952877763674276) (lf 1032288) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119311441748167) (lf 118758396592166) (lf 119311441748167) (lf 119311441748167)) (lf 3424565)) (node (node (lf 29139004465171) (lf 98966515908636) (lf 29139004465171) (lf 29139004465171)) (node (lf 516157) (lf 1130494775867523092) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 8707836070477622345764) (lf 1892547) (lf 1892547)) (lf 3162487)) (node (node (lf 119307280507029) (lf 963857187447767070) (lf 119307280507029) (lf 119307280507029)) (node (lf 1026932878448541828) (lf 138004547862576) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13429720636300764741676) (lf 963877533244899358))) (node (node (node (lf 1335443) (lf 963882476215304227) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 11677728814) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712333) (lf 7305793435686459179020) (lf 1712333) (lf 1712333)) (lf 3293443)) (node (node (lf 13758472331) (lf 10201579544) (lf 13758472331) (lf 13758472331)) (node (lf 1071952929991475342) (lf 963886876946251860) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106603545) (lf 118759604551736) (lf 48934106603545) (lf 48934106603545)) (lf 3457357)) (node (node (lf 86321931657349) (lf 85768349941788) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056347) (lf 1130531059885998102) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 8781623047872106397734) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 1269907) (lf 774711503340535848) (lf 1269907) (lf 1269907)) (node (lf 4765294601) (lf 1130537660042870852) (lf 4765294601) (lf 4765294601)) (lf 16040960209) (lf 107213659029544))) (node (node (node (lf 11074117765) (lf 6641530511643681980440) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 117659824472116) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135158341) (lf 135249460641806) (lf 64327135158341) (lf 64327135158341)) (lf 3326231)) (node (node (lf 2080497671) (lf 6420178592157042720796) (lf 2080497671) (lf 2080497671)) (node (lf 31339638464533) (lf 1130533257969762312) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 134153707094086) (lf 1810635) (lf 1810635)) (lf 3391835)) (node (node (lf 1237015) (lf 7895963155152276619294) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 16846225512) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 7969876246530466807864) (lf 7449927751) (lf 7449927751)) (lf 810737553325326360)) (node (node (lf 999886538786652302) (lf 7896125290236420390952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7047159817) (lf 1130534362850115672) (lf 7047159817) (lf 7047159817)) (lf 7852679253) (lf 94568939520044))) (node (node (node (lf 10134560903) (lf 711652312464211992) (lf 10134560903) (lf 10134560903)) (node (lf 15772000427) (lf 963869284760207412) (lf 15772000427) (lf 15772000427)) (node (lf 134704470204565) (lf 135249997512726) (lf 134704470204565) (lf 134704470204565)) (lf 3309861)) (node (node (lf 114358739894408) (lf 756690507761254428) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424759972) (lf 1130485979371716622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 23623114832) (lf 6789149506826970382372) (lf 23623114832) (lf 23623114832)) (lf 3260771)) (node (node (lf 963857191877664902) (lf 783713203023888414) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 581699) (lf 1130538757407031332) (lf 581699) (lf 581699)) (node (lf 1621353597059760168) (lf 8560262142076933308496) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 10469531676)) (node (node (lf 88255274414891845003001860) (lf 7822230229749414133804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 118756383326216) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1684411689229664342) (lf 954862082686615587)))) (node (node (node (node (lf 1106053) (lf 1335422) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 954857687458938924) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436399631) (lf 7969930263337716285448) (lf 5436399631) (lf 5436399631)) (lf 2056435)) (node (node (lf 756688309476966532) (lf 98966247473176) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763625100) (lf 112158642372672) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 118211661586583) (lf 12348489776) (lf 118211661586583) (lf 118211661586583)) (lf 3391803)) (node (node (lf 46731190542357) (lf 7896017197248293535772) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455200006170) (lf 1130517865612050452) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990851) (lf 936839987327270950) (lf 1990851) (lf 1990851)) (lf 3342711)) (node (node (lf 119307280490633) (lf 7896125284738862252062) (lf 119307280490633) (lf 119307280490633)) (node (lf 712775) (lf 1130517868027969592) (lf 712775) (lf 712775)) (lf 15906676941) (lf 878296496611885096))) (node (node (node (lf 2483101701) (lf 112163273048140) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 963865983540789294) (lf 57727112241161) (lf 57727112241161)) (node (lf 7718232147) (lf 8707800028486463782924) (lf 7718232147) (lf 7718232147)) (lf 3449251)) (node (node (lf 11610988677) (lf 83569326686232) (lf 11610988677) (lf 11610988677)) (node (lf 26941189365801) (lf 1130481580922486792) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510288981) (lf 114362363281476) (lf 6510288981) (lf 6510288981)) (lf 3457359)) (node (node (lf 117108257235077) (lf 918820094346887196) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362575917) (lf 11006148635) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 972885277557686320) (lf 16443613413) (lf 16443613413)) (lf 3539327)) (node (node (lf 1279055281468424212) (lf 98967321215016) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 7047159879) (lf 1130533262130511942) (lf 7047159879) (lf 7047159879)) (lf 1941737) (lf 810742495423397932))) (node (node (node (lf 13221798021) (lf 7822122132363240767512) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 954862082686713908) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135043605) (lf 7969876223440722624526) (lf 64327135043605) (lf 64327135043605)) (lf 3440925)) (node (node (lf 10671480967) (lf 7526983236581629083676) (lf 10671480967) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 1130493675819008012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056415) (lf 130855843250256) (lf 2056415) (lf 2056415)) (lf 3539291)) (node (node (lf 47830836371475) (lf 6641602572536254922782) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243487) (lf 16510050422) (lf 4228243487) (lf 4228243487)) (node (lf 6912794663) (lf 8781623057767711047736) (lf 6912794663) (lf 6912794663)) (lf 83567178965016)) (node (node (lf 303139) (lf 963862685677174824) (lf 303139) (lf 303139)) (node (lf 630859) (lf 1130534364192292972) (lf 630859) (lf 630859)) (lf 13724904574675183108148) (lf 810743593928343587))) (node (node (node (lf 11208351879) (lf 756688308737998872) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 14362001472) (lf 26941055131661) (lf 26941055131661)) (node (lf 9002984002601856041108) (lf 101166076067876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227943)) (node (node (lf 1204243) (lf 774704902110019612) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 137998239137806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 827427) (lf 828752495148138532) (lf 827427) (lf 827427)) (lf 3211625)) (node (node (lf 31337759301653) (lf 7527082316872943042590) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630403) (lf 1130512369261789222) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 9076770976141740277840) (lf 1908965) (lf 1908965)) (lf 756694358199435294)) (node (node (lf 99517145063557) (lf 11543248940) (lf 99517145063557) (lf 99517145063557)) (node (lf 12249124497688531337228) (lf 7674593206973476683784) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023669) (lf 98962489499700)))) (node (node (node (node (lf 1597573) (lf 112163272884288) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 98967723868206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1504262754050588742) (lf 9395634188) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 25502253116)) (node (node (lf 7453250302387237781643) (lf 7896017195049270280216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 117654187327552) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191327264458147414166) (lf 14496235568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408193)) (node (node (lf 46732801187861) (lf 112160655638556) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 16845553686) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 7231952430489609371686) (lf 7852597349) (lf 7852597349)) (lf 3375485)) (node (node (lf 972878684850667668) (lf 954849990877544478) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 126458200121538) (lf 1130538758749208632) (lf 126458200121538) (lf 126458200121538)) (lf 1957999) (lf 810740302842593320))) (node (node (node (lf 4630618117) (lf 116554675683395) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 918829987938271278) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309199059) (lf 91268994875406) (lf 16309199059) (lf 16309199059)) (lf 3178761)) (node (node (lf 13758734477) (lf 918817895323631640) (lf 13758734477) (lf 13758734477)) (node (lf 1369121227842879528) (lf 1130494775062216712) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 119311441764505) (lf 130855037943876) (lf 119311441764505) (lf 119311441764505)) (lf 3375445)) (node (node (lf 117110136348821) (lf 963856090620674076) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 2056240) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 972891874627551280) (lf 16443547813) (lf 16443547813)) (lf 13087260707)) (node (node (lf 990895282651873428) (lf 810740300359565352) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7047094341) (lf 1130522267685158992) (lf 7047094341) (lf 7047094341)) (lf 130857723298000) (lf 94562295316515))) (node (node (node (lf 1543577607) (lf 6346391613663047041048) (lf 1543577607) (lf 1543577607)) (node (lf 1044928033423917192) (lf 7822338320538517733428) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12544308436063486509076) (lf 108861583835156) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3359007)) (node (node (lf 96217938911367) (lf 711654511487467548) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 1130512367516958732) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956932425629850) (lf 135254426697816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440993)) (node (node (lf 87421443301511) (lf 7822194193255813709854) (lf 87421443301511) (lf 87421443301511)) (node (lf 11806208975238779568176) (lf 1130504672546062372) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 7969930296323065118788) (lf 15638257831) (lf 15638257831)) (lf 963853888912908312)) (node (node (lf 1351843) (lf 783720897457799212) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 1130538762775740532) (lf 13758980235) (lf 13758980235)) (lf 16443547861) (lf 918829986595848227))) (node (node (node (lf 13356032135) (lf 774702703086764056) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 117661435084876) (lf 59926672416805) (lf 59926672416805)) (node (lf 48934106587159) (lf 118758262374436) (lf 48934106587159) (lf 48934106587159)) (lf 3326251)) (node (node (lf 5570224147) (lf 774704906270769180) (lf 5570224147) (lf 5570224147)) (node (lf 31339638497305) (lf 1130522263255973902) (lf 31339638497305) (lf 31339638497305)) (node (lf 942147) (lf 1098968476816900132) (lf 942147) (lf 942147)) (lf 3244397)) (node (node (lf 48932092846103) (lf 810734802801426462) (lf 48932092846103) (lf 48932092846103)) (node (lf 5704884293) (lf 1130534359494672422) (lf 5704884293) (lf 5704884293)) (lf 16040960235) (lf 10940039198)) (node (node (lf 125906229436549) (lf 11543511084) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306155323589) (lf 1098953083654111240) (lf 130306155323589) (lf 130306155323589)) (lf 2023609) (lf 548928)))) (node (node (node (node (lf 1597575) (lf 117660831105088) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 11677466670) (lf 26940786663461) (lf 26940786663461)) (node (lf 663629) (lf 135249326424076) (lf 663629) (lf 663629)) (lf 210015244632126)) (node (node (lf 42334217805837) (lf 112160387203096) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 954875279644983372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 16509747248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227973)) (node (node (lf 117108257235091) (lf 10470015004) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466539) (lf 1130511268676403222) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 7969876236634862157862) (lf 7315693605) (lf 7315693605)) (lf 3473789)) (node (node (lf 237595) (lf 94569274638376) (lf 237595) (lf 237595)) (node (lf 1035945575395639430) (lf 1130522266879852612) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943791) (lf 918841537642201128))) (node (node (node (lf 10000343173) (lf 5829873772398985314328) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 963865986225324078) (lf 57727649128457) (lf 57727649128457)) (node (lf 1744981) (lf 108861181181966) (lf 1744981) (lf 1744981)) (lf 3326221)) (node (node (lf 112711552966797) (lf 963853891597418520) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 1130512367248523272) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 118760544075846) (lf 680011) (lf 680011)) (lf 3359063)) (node (node (lf 7822230220957885309074) (lf 6641584558137745408030) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499741) (lf 16845946950) (lf 499741) (lf 499741)) (node (lf 7986815079) (lf 1062968266563715120) (lf 7986815079) (lf 7986815079)) (lf 774708756306296856)) (node (node (lf 1288046537603203086) (lf 954855485616947240) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 7046995977) (lf 1130537660848177232) (lf 7046995977) (lf 7046995977)) (lf 7986896979) (lf 954857684640227372))) (node (node (node (lf 4764852231) (lf 711652308303462424) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 7896161325630509187124) (lf 3154485291) (lf 3154485291)) (node (lf 134704738771141) (lf 738671705970737172) (lf 134704738771141) (lf 134704738771141)) (lf 3178789)) (node (node (lf 14026924169) (lf 92369446043676) (lf 14026924169) (lf 14026924169)) (node (lf 101716973625493) (lf 1130531059214909452) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038111) (lf 135255768875116) (lf 14967038111) (lf 14967038111)) (lf 3539297)) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047669808) (lf 1130531060825522212) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577781959) (lf 8781623064364780814404) (lf 16577781959) (lf 16577781959)) (lf 878288799225069596)) (node (node (lf 1351717) (lf 783720901618548780) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 9127198728) (lf 59928820162629) (lf 59928820162629)) (lf 2023543) (lf 98960341893155))) (node (node (node (lf 9740061028098481635332) (lf 774702707247513624) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739125925) (lf 14227865684) (lf 130303739125925) (lf 130303739125925)) (node (lf 65426781003847) (lf 101166210285606) (lf 65426781003847) (lf 65426781003847)) (lf 3211569)) (node (node (lf 14161207443) (lf 7822203199355556839452) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 1130485979774369812) (lf 12416622761) (lf 12416622761)) (node (lf 1990885) (lf 7969876235535350530084) (lf 1990885) (lf 1990885)) (lf 3178869)) (node (node (lf 48932092846089) (lf 10603986974) (lf 48932092846089) (lf 48932092846089)) (node (lf 125908377247941) (lf 138001863180336) (lf 125908377247941) (lf 125908377247941)) (lf 7315742765) (lf 918821190502998046)) (node (node (lf 8412526037914533249156) (lf 963864884029161516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8707854109071898132676) (lf 8560117987306438590472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443580633) (lf 13691805772))))) (node (node (node (node (node (lf 90119) (lf 1335392) (lf 90119) (lf 90119)) (node (lf 10847144904496058220550) (lf 918828888426643500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898083468) (lf 7674737322161552801800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1777849)) (node (node (lf 11342520453) (lf 7895990173451506008088) (lf 11342520453) (lf 11342520453)) (node (lf 1062944631225090188) (lf 954875276826345536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122610110881991) (lf 127554489745446) (lf 122610110881991) (lf 122610110881991)) (lf 3178809)) (node (node (lf 46731190509587) (lf 810733699129049116) (lf 46731190509587) (lf 46731190509587)) (node (lf 499739) (lf 1130504671472320532) (lf 499739) (lf 499739)) (node (lf 1892515) (lf 8781623046772594769956) (lf 1892515) (lf 1892515)) (lf 3211639)) (node (node (lf 101715094462601) (lf 86867861569566) (lf 101715094462601) (lf 101715094462601)) (node (lf 1026937276495052932) (lf 138004682096688) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726093) (lf 86867861594142))) (node (node (node (lf 1597587) (lf 963882476215304259) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 11677974574) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 7969876222341210996748) (lf 1728595) (lf 1728595)) (lf 3326211)) (node (node (lf 95118293049483) (lf 918817891968090136) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 116556689047636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288983) (lf 127555697705016) (lf 6510288983) (lf 6510288983)) (lf 3490125)) (node (node (lf 99516339658901) (lf 85770363207708) (lf 99516339658901) (lf 99516339658901)) (node (lf 9224227824150015983770) (lf 1130534358420930582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 882806686598234160) (lf 16443580645) (lf 16443580645)) (lf 3408255)) (node (node (lf 1269899) (lf 95668786282536) (lf 1269899) (lf 1269899)) (node (lf 5973352519) (lf 1130517868967493702) (lf 5973352519) (lf 5973352519)) (lf 1958121) (lf 783720896249823267))) (node (node (node (lf 13221601413) (lf 85772107743256) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 12080382004) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135158293) (lf 7969732108252646506510) (lf 64327135158293) (lf 64327135158293)) (lf 3424537)) (node (node (lf 3154370575) (lf 6641539521041959993372) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864357) (lf 1130534357481406472) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 135253218738246) (lf 2056413) (lf 2056413)) (lf 3440987)) (node (node (lf 17044108140563) (lf 756691605259616286) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362592303) (lf 16846258284) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 8560172056890246201400) (lf 7449927719) (lf 7449927719)) (lf 878300893584719896)) (node (node (lf 999903581552459926) (lf 918826689403387944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12101532535098593296452) (lf 1130537661385048152) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 7852679221) (lf 94564442988588))) (node (node (node (lf 11208302727) (lf 6346436649659320827928) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 98964503003188) (lf 11745452171) (lf 11745452171)) (node (lf 9003002018649834406084) (lf 738672805482364950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326245)) (node (node (lf 13959807116) (lf 6420241642551826022428) (lf 13959807116) (lf 13959807116)) (node (lf 9002857885867424759956) (lf 9529679886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556769360) (lf 7969741127546529169444) (lf 193520556769360) (lf 193520556769360)) (lf 3309923)) (node (node (lf 963857191810515078) (lf 783713205037154334) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 614467) (lf 137999849750566) (lf 614467) (lf 614467)) (node (lf 1908967) (lf 8707836094666878156880) (lf 1908967) (lf 1908967)) (lf 13087506460)) (node (node (lf 99517413531813) (lf 7896017206044386557996) (lf 99517413531813) (lf 99517413531813)) (node (lf 12248998395249496195084) (lf 127552476479496) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16577880279) (lf 954862087988478004)))) (node (node (node (node (lf 1138821) (lf 1032259) (lf 1138821) (lf 1138821)) (node (lf 127005338427527) (lf 963864884700430380) (lf 127005338427527) (lf 127005338427527)) (node (lf 7449747471) (lf 8560226073697495678984) (lf 7449747471) (lf 7449747471)) (lf 2056427)) (node (node (lf 1006739467) (lf 810731500105793560) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 963886874261880896) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 13153894448) (lf 122609976533143) (lf 122609976533143)) (lf 3506491)) (node (node (lf 46732801155093) (lf 810733701276532764) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 1130522263658627092) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 972868784883105830) (lf 1990819) (lf 1990819)) (lf 3449251)) (node (node (lf 119309428007049) (lf 918821191845249054) (lf 119309428007049) (lf 119309428007049)) (node (lf 6912925767) (lf 1130522266074546232) (lf 6912925767) (lf 6912925767)) (lf 15906676909) (lf 783718705078321192))) (node (node (node (lf 4630585349) (lf 112163273293900) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061861) (lf 95663954591790) (lf 31339370061861) (lf 31339370061861)) (node (lf 5839151123) (lf 8560262104693537964044) (lf 5839151123) (lf 5839151123)) (lf 3482023)) (node (node (lf 13758472325) (lf 83571339952152) (lf 13758472325) (lf 13758472325)) (node (lf 35737416622125) (lf 1130484879457419272) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332377) (lf 118760409858116) (lf 53332287332377) (lf 53332287332377)) (lf 3162451)) (node (node (lf 117110136316053) (lf 954848889352650780) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362575901) (lf 16845668388) (lf 4362575901) (lf 4362575901)) (node (lf 15906676933) (lf 1044942872669356080) (lf 15906676933) (lf 15906676933)) (lf 107213658325027)) (node (node (lf 1279055281468424204) (lf 7527082322370501181480) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 5973270537) (lf 1130534361642156102) (lf 5973270537) (lf 5973270537)) (lf 15906709713) (lf 878300894926897196))) (node (node (node (lf 7231862348606289805445) (lf 7895909108658213191704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 963869282075672628) (lf 128104447385737) (lf 128104447385737)) (node (lf 12544308436063486623812) (lf 8781623034677966864398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3473693)) (node (node (lf 11745222791) (lf 7822131141761518780444) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 1130494775330652172) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 134154378182736) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 10256777027746147745798) (lf 94568603549726) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341871) (lf 16846340214) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 7674737355146901635140) (lf 16040927463) (lf 16040927463)) (lf 918823944382414872)) (node (node (lf 319523) (lf 963862687690440744) (lf 319523) (lf 319523)) (node (lf 876619) (lf 1130537662727225452) (lf 876619) (lf 876619)) (lf 16443662549) (lf 11677319203))) (node (node (node (lf 13355835527) (lf 6420241640352802766872) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 786496) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002017000365523092) (lf 107763145932836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260711)) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1130504671069667342) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 891802890870849572) (lf 876647) (lf 876647)) (lf 3342697)) (node (node (lf 48929945346069) (lf 7822230222052832739358) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663171) (lf 1130517866820010022) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 8707908156658962727000) (lf 15638241449) (lf 15638241449)) (lf 774706001822973982)) (node (node (lf 125906229469349) (lf 112161729380396) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 8560036922513145774088) (lf 114912724082885) (lf 114912724082885)) (lf 16577896633) (lf 107214464090164)))) (node (node (node (node (lf 1138823) (lf 116553870237760) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 810743594733699118) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1504246260973486094) (lf 107761535320076) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 208914994790460)) (node (node (lf 1155085) (lf 810731502253277208) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 117656200593472) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798002144061571222) (lf 15570108464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506497)) (node (node (lf 83418980840614172431630340) (lf 116558702215196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564851) (lf 1130494776001740822) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 7674674288259443916838) (lf 7047258181) (lf 7047258181)) (lf 3391869)) (node (node (lf 7969822186296669536392) (lf 86869875097630) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117661100425350) (lf 891820483057057819) (lf 117661100425350) (lf 117661100425350)) (lf 8523735147) (lf 11275624488))) (node (node (node (lf 2483200005) (lf 116561319559252) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 918829989951537198) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 9529851918) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 95118293049477) (lf 7896161310237346398232) (lf 95118293049477) (lf 95118293049477)) (node (lf 11289920812058490978322) (lf 137997836484616) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14564384921) (lf 134153572876356) (lf 14564384921) (lf 14564384921)) (lf 3391829)) (node (node (lf 117110136283269) (lf 85770363469852) (lf 117110136283269) (lf 117110136283269)) (node (lf 499765) (lf 16845832248) (lf 499765) (lf 499765)) (node (lf 15369543845) (lf 1044949469739221040) (lf 15369543845) (lf 15369543845)) (lf 734172511369134104)) (node (node (lf 990895282651873420) (lf 112161460944936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436383241) (lf 1130531063778312272) (lf 5436383241) (lf 5436383241)) (lf 7986913395) (lf 94562496806956))) (node (node (node (lf 2617319431) (lf 6420178589958019465240) (lf 2617319431) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 7896125296833490157620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311307530437) (lf 118757188632596) (lf 119311307530437) (lf 119311307530437)) (lf 3408159)) (node (node (lf 783713206178758790) (lf 6346436651858344083484) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 1130517865075179532) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804045) (lf 129757942218856) (lf 14832804045) (lf 14832804045)) (lf 3473761)) (node (node (lf 118208171548823) (lf 7895981169550786134046) (lf 118208171548823) (lf 118208171548823)) (node (lf 11806208975238779568176) (lf 1130511269615927332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577847527) (lf 8560226106682844512324) (lf 16577847527) (lf 16577847527)) (lf 963877532842246168)) (node (node (lf 1368227) (lf 7822203208151649861676) (lf 1368227) (lf 1368227)) (node (lf 1053954476615417994) (lf 81372987424776) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443547829) (lf 95663954616366))) (node (node (node (lf 7305658333200028598407) (lf 7527046284777389129752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 13690994764) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426915254343) (lf 127554355527716) (lf 65426915254343) (lf 65426915254343)) (lf 3506477)) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 1130531059349127182) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 1107975676205858852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342701)) (node (node (lf 31337759285257) (lf 10603724830) (lf 31337759285257) (lf 31337759285257)) (node (lf 55531042086981) (lf 1130537658029604902) (lf 55531042086981) (lf 55531042086981)) (lf 9224444023324234301610) (lf 89620801388574)) (node (node (lf 6641602578041397330052) (lf 11543756844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724033677) (lf 7231952413996934955016) (lf 114912724033677) (lf 114912724033677)) (lf 2007273) (lf 1597504)))) (node (node (node (node (lf 1204363) (lf 6442999872) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 112161863598126) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510223437) (lf 7969732107153134878732) (lf 6510223437) (lf 6510223437)) (lf 3162371)) (node (node (lf 9887797121270128132100) (lf 116558433779736) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 963882476886474828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1777753) (lf 107764488110136) (lf 1777753) (lf 1777753)) (lf 3457353)) (node (node (lf 99516339626131) (lf 918820090991345692) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056371) (lf 1130512368188047382) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 8560172046994641551398) (lf 7852564549) (lf 7852564549)) (lf 3506557)) (node (node (lf 253979) (lf 7822194198753371848744) (lf 253979) (lf 253979)) (node (lf 5436399685) (lf 1130531062973005892) (lf 5436399685) (lf 5436399685)) (lf 16040911023) (lf 954870334661230632))) (node (node (node (lf 11074084997) (lf 6198808653873847435288) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 12080119860) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933972369477) (lf 114358739402766) (lf 48933972369477) (lf 48933972369477)) (lf 3195157)) (node (node (lf 7527046286980775231620) (lf 83571340214296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 1130517864806744072) (lf 31339638579221) (lf 31339638579221)) (node (lf 190221015138330) (lf 127556637229126) (lf 190221015138330) (lf 190221015138330)) (lf 3408215)) (node (node (lf 7822230218758660702340) (lf 92369580261406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 16846028880) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 1071975465952673840) (lf 7047274567) (lf 7047274567)) (lf 878296495538143256)) (node (node (lf 1288063580369010710) (lf 963862685005905960) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 7047159889) (lf 1130538760359821392) (lf 7047159889) (lf 7047159889)) (lf 16577880275) (lf 954870334929666092))) (node (node (node (lf 2617434119) (lf 7526983234382605828120) (lf 2617434119) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 954862083492184116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 107762206408726) (lf 119311307415701) (lf 119311307415701)) (lf 3195173)) (node (node (lf 14026907785) (lf 756690503600504860) (lf 14026907785) (lf 14026907785)) (node (lf 103915996881045) (lf 1130533258238197772) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520556769360) (lf 135255903092846) (lf 193520556769360) (lf 193520556769360)) (lf 3162467)) (node (node (lf 711652314142883974) (lf 783713200876404766) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1441187618913452080) (lf 1130533259848810532) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16577781927) (lf 7969930297422576746566) (lf 16577781927) (lf 16577781927)) (lf 810733698323603484)) (node (node (lf 29140078370853) (lf 98967589650476) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 101164197019656) (lf 44535388872717) (lf 44535388872717)) (lf 69826975260759) (lf 98960543318068))) (node (node (node (lf 10268778631) (lf 95667712540696) (lf 10268778631) (lf 10268778631)) (node (lf 130304812884133) (lf 14228111444) (lf 130304812884133) (lf 130304812884133)) (node (lf 65426781003799) (lf 107763280150566) (lf 65426781003799) (lf 65426781003799)) (lf 3244337)) (node (node (lf 7748434236364146507923) (lf 7895990175650529263644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 9932333076) (lf 12416622745) (lf 12416622745)) (node (lf 1876163) (lf 8560172045895129923620) (lf 1876163) (lf 1876163)) (lf 3195253)) (node (node (lf 10330573028832560971784) (lf 10604232734) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 117111747289221) (lf 138001997414448) (lf 117111747289221) (lf 117111747289221)) (lf 7315693645) (lf 918841536971112478)) (node (node (lf 8412526040113556504708) (lf 94564442964012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8117504253868195217548) (lf 7305793433487435923464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443580601) (lf 14227767363))))) (node (node (node (node (node (lf 286739) (lf 786499) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 918828890439909420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747531) (lf 7969885227341442498568) (lf 7449747531) (lf 7449747531)) (lf 15638143161)) (node (node (lf 92919001325701) (lf 783709904489005080) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763674252) (lf 963882476215304256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804250415303) (lf 130853024677926) (lf 135804250415303) (lf 135804250415303)) (lf 3211577)) (node (node (lf 15944596496389) (lf 7527082315773431414812) (lf 15944596496389) (lf 15944596496389)) (node (lf 516147) (lf 1130511268542185492) (lf 516147) (lf 516147)) (node (lf 1925315) (lf 828753594659766310) (lf 1925315) (lf 1925315)) (lf 3252619)) (node (node (lf 119307280507017) (lf 86869874835486) (lf 119307280507017) (lf 119307280507017)) (node (lf 8412670172895966150788) (lf 1130511270958104632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726061) (lf 89620801896478))) (node (node (node (lf 7158066364012550996100) (lf 112161125564492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 918829986595995694) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839167571) (lf 7969885229540465754124) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 112710479093899) (lf 954846689523925016) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 117656200675414) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348761) (lf 135252279214136) (lf 53332287348761) (lf 53332287348761)) (lf 3359055)) (node (node (lf 117108525703317) (lf 7896125283639350624284) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 1130537656955863062) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 936849882931986480) (lf 15638241477) (lf 15638241477)) (lf 3473791)) (node (node (lf 1286173) (lf 783718698434543656) (lf 1286173) (lf 1286173)) (node (lf 7047094343) (lf 1130522267014070342) (lf 7047094343) (lf 7047094343)) (lf 16040927441) (lf 783720897659125804))) (node (node (node (lf 11074183301) (lf 702645109048705048) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 12080627764) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972254741) (lf 7969741115451901263886) (lf 48933972254741) (lf 48933972254741)) (lf 3375389)) (node (node (lf 10671480971) (lf 86871887822876) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 1130537656016338952) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827027) (lf 118761215164496) (lf 1827027) (lf 1827027)) (lf 3473755)) (node (node (lf 17044108140551) (lf 756691607272882206) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362592287) (lf 16846274670) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 7969930289725995352120) (lf 7986798663) (lf 7986798663)) (lf 10939990040)) (node (node (lf 999903581552459918) (lf 918826691416653864) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12101460473105837752328) (lf 1130538760896692312) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 7852564565) (lf 107213927219244))) (node (node (node (lf 13355786375) (lf 7527028270378879615000) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 13690830912) (lf 15772016811) (lf 15772016811)) (node (lf 8117540287063797563540) (lf 91270471270436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162407)) (node (node (lf 13959807112) (lf 6641602571436743295004) (lf 13959807112) (lf 13959807112)) (node (lf 9002839869819446395028) (lf 16845488142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843877) (lf 8560036937906308562980) (lf 843877) (lf 843877)) (lf 3342691)) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 1130504672680280102) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 8781623070961850581072) (lf 15638257833) (lf 15638257833)) (lf 89620667170844)) (node (node (lf 95119098552453) (lf 810742497369554988) (lf 95119098552453) (lf 95119098552453)) (node (lf 12249124497688531386380) (lf 135249057988616) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16577781975) (lf 963869282075574307)))) (node (node (node (node (lf 1204357) (lf 1597566) (lf 1204357) (lf 1204357)) (node (lf 783718705347707014) (lf 963864886713696300) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449698319) (lf 8560262102494514708488) (lf 7449698319) (lf 7449698319)) (lf 25502318700)) (node (node (lf 9597722763) (lf 7527082313574408159256) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 116554675683392) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116066455) (lf 13288128560) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 29139004465157) (lf 810733703289798684) (lf 29139004465157) (lf 29139004465157)) (node (lf 1548467) (lf 1130537656821645332) (lf 1548467) (lf 1548467)) (node (lf 8929278100447367282850) (lf 1044926379994775590) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3187075)) (node (node (lf 828746454143238280) (lf 918821193858514974) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5839052807) (lf 1130534360702631992) (lf 5839052807) (lf 5839052807)) (lf 15906480301) (lf 783718698635870248))) (node (node (node (lf 1409392645) (lf 963886874261880899) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 95665967857710) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 8707836057283482812428) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3514795)) (node (node (lf 11611119757) (lf 7822338305145354944536) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622121) (lf 16845438984) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510288921) (lf 127556503011396) (lf 6510288921) (lf 6510288921)) (lf 3293523)) (node (node (lf 99516339626117) (lf 954848891365916700) (lf 99516339626117) (lf 99516339626117)) (node (lf 532541) (lf 16845684774) (lf 532541) (lf 532541)) (node (lf 15906676901) (lf 936857579513495600) (lf 15906676901) (lf 15906676901)) (lf 107214061027363)) (node (node (lf 846763051944411276) (lf 7896017203845363302440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047012361) (lf 1130537660177088582) (lf 7047012361) (lf 7047012361)) (lf 1941713) (lf 11544059948))) (node (node (node (lf 1105927) (lf 702645113209454616) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 98962489475124) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12544182333624451366932) (lf 82473304375316) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3490077)) (node (node (lf 11745353871) (lf 7895918118056491204636) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025196665124454420) (lf 137998104920076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056403) (lf 135253889826896) (lf 2056403) (lf 2056403)) (lf 3375457)) (node (node (lf 87421443301523) (lf 774706001621647390) (lf 87421443301523) (lf 87421443301523)) (node (lf 8523341855) (lf 1130494776941264932) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 7969885260326791331908) (lf 16577798375) (lf 16577798375)) (lf 918841536568459288)) (node (node (lf 352291) (lf 92367433236520) (lf 352291) (lf 352291)) (node (lf 614411) (lf 1130537662861443182) (lf 614411) (lf 614411)) (lf 16443662517) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 6641602569237720039448) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 1032256) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834291348) (lf 108862657576996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309863)) (node (node (lf 5570207763) (lf 7895981168451274506268) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542185) (lf 1130511268139532302) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 972867685371478052) (lf 942183) (lf 942183)) (lf 3178861)) (node (node (lf 31337759301641) (lf 7896017198347805163550) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 1130522264866586662) (lf 1728707) (lf 1728707)) (node (lf 1908905) (lf 8781695132953935151192) (lf 1908905) (lf 1908905)) (lf 810734797835231262)) (node (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 882780298319101960) (lf 130305886871749) (lf 130305886871749)) (lf 2023657) (lf 524323)))) (node (node (node (node (lf 1204359) (lf 116561319460928) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 7527082325669036064814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1504262754050588686) (lf 108861046964236) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 210015244697710)) (node (node (lf 42333143932939) (lf 810731504266543128) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060943) (lf 8456503360) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076770979996205891734) (lf 15838576688) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522881)) (node (node (lf 86321931657363) (lf 117658213859356) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564843) (lf 137998776008726) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 7969822193439333613606) (lf 7047258149) (lf 7047258149)) (lf 3416479)) (node (node (lf 972878684850667656) (lf 6420241649148895789096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 126457193447558) (lf 1130512371275055172) (lf 126457193447558) (lf 126457193447558)) (lf 8523735143) (lf 92369916002344))) (node (node (node (lf 4630814725) (lf 116561319805012) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 954858784957300782) (lf 31339370061833) (lf 31339370061833)) (node (lf 16309215443) (lf 101164599672846) (lf 16309215443) (lf 16309215443)) (lf 3195149)) (node (node (lf 112710479093893) (lf 954846690329395224) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 1130504670667014152) (lf 12148170899) (lf 12148170899)) (node (lf 14564368537) (lf 135253084520516) (lf 14564368537) (lf 14564368537)) (lf 3424597)) (node (node (lf 6641530511650192507012) (lf 6346436652957855711262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009373) (lf 13153894427) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 1062963868517138480) (lf 1892455) (lf 1892455)) (lf 711652306357305368)) (node (node (lf 8117414155484147122316) (lf 117659019165736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047159877) (lf 1130533262801600592) (lf 7047159877) (lf 7047159877)) (lf 7852679251) (lf 107213926957100))) (node (node (node (lf 1543626759) (lf 6641539518842936737816) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962468488) (lf 918833286473154612) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470319301) (lf 127553281785876) (lf 134704470319301) (lf 134704470319301)) (lf 3473695)) (node (node (lf 9597722761) (lf 6420223628153316507676) (lf 9597722761) (lf 9597722761)) (node (lf 103916265447589) (lf 972862741059141644) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832803997) (lf 130857453863016) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 118207768879239) (lf 774706005782396958) (lf 118207768879239) (lf 118207768879239)) (node (lf 1441187619047702584) (lf 1130512369127571492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 8560262135479863541828) (lf 16040911047) (lf 16040911047)) (lf 107212585041944)) (node (node (lf 1400995) (lf 7895990184446622285868) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 82472499068936) (lf 1679437) (lf 1679437)) (lf 16443416757) (lf 12080930868))) (node (node (node (lf 1122313) (lf 7822194189957278826520) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 13691240524) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 135250937036836) (lf 48934106488855) (lf 48934106488855)) (lf 3457327)) (node (node (lf 14161191059) (lf 783712101364776988) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423310975000) (lf 1130534357884059662) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892581) (lf 8560118002699601379364) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 48929945329673) (lf 112160789856286) (lf 48929945329673) (lf 48929945329673)) (node (lf 46734412128261) (lf 1130538757541249062) (lf 46734412128261) (lf 46734412128261)) (lf 1941613) (lf 86865915412510)) (node (node (lf 8412526040113757855906) (lf 918828887084367916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306960629957) (lf 7305739390291907379208) (lf 130306960629957) (lf 130306960629957)) (lf 2007257) (lf 13690830883)))) (node (node (node (node (lf 1335435) (lf 10939777088) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 116559910174766) (lf 57727112241189) (lf 57727112241189)) (node (lf 794705) (lf 936825693676109836) (lf 794705) (lf 794705)) (lf 3187075)) (node (node (lf 10537246859) (lf 117657945423896) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 112158642536524) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332287348821) (lf 108863999754296) (lf 53332287348821) (lf 53332287348821)) (lf 3375437)) (node (node (lf 117108525670547) (lf 954848888547180572) (lf 117108525670547) (lf 117108525670547)) (node (lf 1400987) (lf 1130517865746268182) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 7969930279830390702118) (lf 7852564517) (lf 7852564517)) (lf 3539325)) (node (node (lf 1286299) (lf 7895981175048344272936) (lf 1286299) (lf 1286299)) (node (lf 5973270597) (lf 1130533261996294212) (lf 5973270597) (lf 5973270597)) (lf 131407344877742) (lf 107213658783784))) (node (node (node (lf 13221568645) (lf 6346382606463792283672) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 112162266251316) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327403610195) (lf 127552879132686) (lf 64327403610195) (lf 64327403610195)) (lf 3277077)) (node (node (lf 1171471) (lf 6198817663272125448220) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 1130522262853320712) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827037) (lf 129755660517446) (lf 1827037) (lf 1827037)) (lf 3424599)) (node (node (lf 7822230220957683957892) (lf 756691603112132638) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 14496235547) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 1099005860212703280) (lf 7047274535) (lf 7047274535)) (lf 783709901133471768)) (node (node (lf 1288063580369010702) (lf 92365419708456) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 5973352457) (lf 1130531064315183192) (lf 5973352457) (lf 5973352457)) (lf 9224480056519836713138) (lf 963864884029186092))) (node (node (node (lf 4765048839) (lf 7822131139562495524888) (lf 4765048839) (lf 4765048839)) (node (lf 11745468587) (lf 954862085505450036) (lf 11745468587) (lf 11745468587)) (node (lf 134704738771093) (lf 108861718052886) (lf 134704738771093) (lf 134704738771093)) (lf 3227941)) (node (node (lf 9530605704) (lf 7527028272577902870556) (lf 9530605704) (lf 9530605704)) (node (lf 134702322458773) (lf 1130534357749841932) (lf 134702322458773) (lf 134702322458773)) (node (lf 193520556769360) (lf 135256305746036) (lf 193520556769360) (lf 193520556769360)) (lf 3195235)) (node (node (lf 963857191877664914) (lf 7527055295275178770462) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1597507) (lf 1130534359360454692) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 8560226107782356140102) (lf 15503777959) (lf 15503777959)) (lf 810737553593761820)) (node (node (lf 88255274414894044227608610) (lf 810742495222071340) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 59928820162573) (lf 107761266884616) (lf 59928820162573) (lf 59928820162573)) (lf 69826975162455) (lf 918833285130903604))) (node (node (node (lf 11342520455) (lf 783709902341521432) (lf 11342520455) (lf 11342520455)) (node (lf 130303739076749) (lf 14362083414) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 108862791794726) (lf 65426780905495) (lf 65426780905495)) (lf 3195187)) (node (node (lf 1220629) (lf 783712103512260636) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 16845537300) (lf 12416524441) (lf 12416524441)) (node (lf 1876131) (lf 7969885242734605287460) (lf 1876131) (lf 1876131)) (lf 3277173)) (node (node (lf 84122774184073) (lf 918821190502973470) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026937276964839618) (lf 138002668585008) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7315693613) (lf 954849988058832926)) (node (node (lf 10846892702916925472774) (lf 94566456229932) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8707800064226900869260) (lf 7674728314962298044424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443449529) (lf 14228676692))))))
set_option maxRecDepth 524288 in
private def p23514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1876387861c89eb1b9c27a46c58dca13d2361c6e309e91b0637084f4897b1b2c25e46b18d8a12f2357c6c709791ab636084bc8d1b1b2425e468b8d8612f2217c6b1085d1a06356842e8cff1abc217430b8d1a0c2a339c68b06150ad633f82b48c431a0415a425d8ce60972004c6210011187630e80088c47188c00446258c4a0022703c19f1c0d38ae02f8e2a9c3b0dac70e467783a619da707c60b1c1d37ce1198df29bc30da46f0439580e20e526edc3691bb50e66038839881fb068c07e45bf8c1616fa109c1d5042508460ea821087ab0db41ea41af833e06ba0d8c19f036106de0cf81b683fb074c0fe41fb83a607ea0fbc1d303ed07e60e981f8841f0754107438186d20e021c3c369070d15d6306857483eb074c0fa41c38342070a0e4c1a1039107060d081c09ccf0cec308438386d20e0a1bfc36906fd36d60398db48ccb0da43324e6587ea0e0a731c0270a06084a145c14f004d0a161428311051539860338e5f8aae37226e1c0671b8538ee2968e3a9cbb019410ac1d50ab20852338c68f0ce139561148e548c8716d423f86429c7300fc7124e29845238a2321c14d0bc638e432140a789b2029a72dc6d10d6b1c5c35a4e59857604521a9cd9d06a536de0398db69caf03dc2694205839a081272ac1cd0a7e0812729c06f042d37ee0e68dfa812302442694e4583123912728c63300f5393e33884f50d1e1b9a71ec0711c79387e02e8e1e9c9b135423446df8aa20e5e1b58067072d001e2a085710bc61c1438587110d1e1b7c32184f5000e0532378c7110de1392e28e844b0b95392627582b29c8f062c722c03b0115390e2938e2c8e0319c42e5868f0e0138b622e8e2c8d131c8c344830a9b6707546d9446f82fe022a235c46b098211ba720c0c9004d0e161b483849c0f135c0d8466786360a7a275ce070ccd139e27584e7040938ee1b48e3a85b30b6416983249c7f15c42c14e3d8aa20e6271dc04507f20e0a71cc68f0e1538de38886df09e938d60ea82149c67178c37d87038e1e1c0a2a4c1cd00aa1522716c3691c5938c632486549c5f07342a4c549040938b602483849c5707342a582048ddb1bb43384e29858e37c47104e2789920fea6fdc295040512661b58dfa892f125c26384989bfb01cc6e1445b8a62116c6fe4d8986d23622376c68f0dda158a712c1871c47018c0454df3839637ca710c1cd0a7e0174102439386d60e4a70fc1cd01da05ac102814d0cda190637b86409c3b01b41cb42eb83d604d4173c2eb061e0b9a6d9c0731b65386e0aa84db0929386609384d708d1178627a85e10dbe1c443824163865e0ce44ef415f82c6005c0af4e1783a6010c0fa4e15868e37926c6c0f5026d029e00e80a71b1919de29a81fc853719dc14d4e138b3e16ca708c11f1c21085e0ea855d042d384626b835c836b067c0da4e0f886616fa706c6eb0dfb1c4437e4e0b83ae09840134e098032143a37fc6f70dfd1c1e0ea85590a1d18ce34b86328cfb1c1c33e4e078e1e19e2702c3c1074e2aea701cb9105862c3a700c44d1bff1c6435bc70d0d6d37f61b48dfb807e0e122dec50f0c1616f42694715868a0d52314c7150c5237e636884e09bef0cb41ab4c759bee37e4642821b18e937e6118822518cd37de6348c95043e31e20f0c1cb03c137d631c865e9be70b0c28b803503c537c617b86670e1e1a126f7c0f5027137b61e583e49bcb37942704deb833a0d2c06281be9bab0d146ea4de9867216043094de789c637961ac8de38dae1b6434a41c5834207120d5c4ab09b905060cd84e1089206aa09dc13b001e05026f0c04907010e6e038839a9bbf138c6eec61b0c8b1c84367448f8e1a19121cdc36b091e156c1cd4ddb8a4e0dfa230c51703c10e661b5839888af115c23084d29bb313542004dd78bae18226eac32f06b1374e07a8160872b0dac1ca4dd18862134a31ec7110c79373e32e86ea8ccb14d402583828cbb1c4432e439589120e52313c5511b910e662448398834b189c3324093834a024a6e6c36b072937261b583969b870dac6e446539b86194a6e5c5930549195e31686569b0f1b3c27146ab9b0e1aaa6e4c55f072d371e0ea82169b8b0d040d94dc38e461b3a6e0c131023e009a6dfc11b0256009a6dec25f054906ce26b81b29b7713542334db986d60e6a6dbc36b0abe0e6a6dac1d50abe085a31cc7070c711a9e39186a68c7f1bdc31f46f38e0e1bca6d9c55f04291aee39186ba9b631924368462d8c5a1aaa6d7cd810da11afe35d87230e2518ae31586be8c9f13643274dad8d061c3438c4dab84be0a826d4c62f0e39369e04a85771b41369609a837d08dd368e0eb81d90649368612f82869b3f36441ab4d9d8d26192638b86489b3736441aa4d9983ca0cf41404d9781fe17042344d9584be0cf41924d93833606aa6c8cd810d25363e19f812506b936360da81b1067e04f26c5c12d0331362629883848dbb196c34bc70f0ccd18c631886968c3f187c36e84f48cef19dc30d4d878df21c9a33bc7270df219da6c2c0f5004d071e0d081c69b0710c42344d818e2e1c526bfc6911afb1c8c32946598e521b6432c47218e461c826bdc095050d35e619e82829aef0d646bac7210e461a42327c19f01760d040da462f8c5e193a0d9c19f024e06ca1aec19f03650d6e1ae830306b535ce0cd832d035535c60ce83470379) (q (ReplayFast.packedGroup 6 0x19246c08d931de6399a7c9c10b1f230cec6c94f8f815e3cc27c6c20b0b3a36aa7c5c6cf09c13de60588f4095b315bc7bc4ad795b22b5c2694f89862e0c341414f87867e06ca08ac08d005e04527c2c14903793e0e27086458c8a186225ec3cb09793e0625f84c71e0b175c7824f7f86360c3c0f282829dc30cf417d81e51dc23bda7bec4d903693dee23d868a9ef302bc1a081e505f6366412c831b00fe0214170811d1c150fde0f2825884ff010c13f81fc87df0fbc1fb84d2880b01542024e55809239527bbc06301ea05fc0b041e38592078a7bac0370a420782704c01b1c110fce1f986649ee7181c17241ff84460a4c0b780510c6607fa7b8c06b01a93dbe19d86129ecb35fc1ab4e9f80e63a7a724cf651d6918fe14a8e491bf5045631f8114834b14b401f81a49edb0b144cc4f6b8c6e0272728c0551ca237ea6facdf501390a9e02382a69d6b08c475a4f69809236322b9c5730e0d06961f9838280f7069427a405380a605a403d4f67811a02727b2c65f0cfa0aca7b1c55f1c39151614b82b289d7040431142138aa6084a101c2950a8a015415984eb04053d861a3835689db13b42b14f5f813606b27aec12d05f206527adc5850b16143a7accd9f0c253d5e0ac815b004d3d560cd868a854f0b7c1534f5384ca0a927a8c4db02aa070a7a7c4db02aa071214dc34d0b320a6a7a6c4cd099212527a5c1bf1e93194c2704f3b89663cea7a3cd55181a0e8c6af4f45812a02fc072427986560ab413c4f43811203a2153c53303f90a8e153831705453d060938e069e630cfc7984f3f9dd237a213cc25b04f13cf621386ac9e77049c2334f39816206c279bc43901f93cd6035820e88a3114438c4f33869e186a798c125035d3bce07f8ef29e5f0cdc76c85c90ca21c7c7964dcb817e372a0fbc52f03ed3cb62c086149e57022417f856f04b13ca61e583e68d6f164c30d44518d6e1142793c58d0b0e143a792c08301d13c8e1a486189e430bbc38a4f1f866a17243084f1d868202bc0d78117024601f40448e0b1df93c6e1e586ac9e3302ac05080269e2f13242004f1587a610041fe8f138a5a0e12346c68d0e393c466cd86109e1f0d54786cd910c253c2e23484cd08013c2676883e29e0f0f2c1f14f05825a11a2166c335059a1842781c53107053c062ac82109dff10d407e4efd815e06bc1438281024614bc0fd4efb867615dc3094ef9824a0b9277bc1e505c53bd621884929de717041724ef1815e06ba777c3cb082d3bb609682e49dd7018406a4ee98e3a1a9426e4ee78b1e02cc14346578cae105a772c659037d1aae1e586aa9dc7166430d4dad8212364a166cdad05991aae30d86ab082d3b8618d82829dbf04cc1ae4edd8d1e1ca276dc6b708993b66198809b0353044c0d44ed7819e0a9276ac55304213b4e2ad83969da31a3c38e4ecf8a6607da766c5811bd2026c38d86a307cd3b2e05781b481ef011c07b4ec9808e07d2763c52903ed3b160fb81f509ee002c1094ec380e23732760c5211d353afe294803d03f10146028807a9b0b01a46c24ebd8a96080a736c06b1cd903de07b81369cbf01b472f4ebb8d2e081275cc04303f13abe29a8eae9d53011c7544eb7808a0e0275ac5171d353ace29a804b070d3ac607a82db02793abe02583848907121424184d29d5b149c3664ce180923382366c0450d993aae1f386af8d461aba6fdc5451bf53aa612585291d4f0b6c0fd4ea580e6189a2bac2c50ae93a8e03886269d43154470e45758a3e078a1e8c3d10ae93a7e2af82129d3b01940454e9b806209c40f04e9980ba081274bc53303f53a5625f84949d2713dc6e44e91867a3682747c0b307fd3a360a880fc9d17397c2d94e8980c606140454e87849a3a0e0328e829d0b397c31385b29d07154c71a4e818a6a07ea73fc317050d39f629a81f89cf700f40fa4e799be639de32e86eb0ac539d617681929ce7049419f84d906b9101629f822b04050ffe1ff84c3080939c600e81609cdf163c2d94e6d853a15646e34e6b89c239a634586d09ccb099c2874e0d8316383272ac463070d383621d81389bdb19246b94dd3862206d26d2c05d1ca936260b98479113d33fe09080fc99eb33bc23c8cf499f30a4c1014cf7807e33c6293838299c70adc07e46e38dc633dc671822519d5339e26a8c3188ce13341fe46f99862251437c8c7099c3118c6c4494580ce373236bc0670dad1c8e1e980928e2f107c4a247118c4619ba387c059052614fc101470d8dd2158a384c26b057a19ca37cc40b18dd1bde29683828dcf14ec2da85631c1a172a372c09f004d1b8e3718cf10442339a371c22904723382370c6e119fe0e7467d46e187620e9467c46d98a22158a31fc63f00111b5e2a88db88d9b0da473246cb80de374a273c05d09cd11860e584608d9310746f6469989aa36920dfc19d037d077e0e581de83c7072c0f141ad833606b20d4c19b03510de61b08378837b06740de41bb833a06ea103c1cd040d07fe0e681fe840707341014201839a0802328c6990ca11a3636c868c8d4b1b6436b468f8db21a9212ec68f04b9189634786248c771a3c31d467f8d9a19fa311c6cd0c451a8e37c86a28d3b1be434e46838e1a1a0a345c7170d1519ce38b86728d431c5c35046ad8e461ab2310c6f70c411b1e37b8708856b1c4415a46378e2218da340c70f0d01) (ReplayFast.packedGroup 6 0x4405e437f8a5a0dfa1c3c52d070d432601d8fcf01150ba601d82e89e933d240de50c786360c4417450c5843a31a2861c4211e7d430603380e6990f0a5c1498c86a17f1a9427150bd852e0a4c691419580d201840ca5027865e409c7fc4f7d81623df285dcd3b2173308485bc27719dd42d61a3865389c6194c0df50b386963d2a858c4c101f942be8578939055a24da857c2af05622522856c3471e9539c600a8e708ba7135c76545cd8b9a174a6cecf5f1b3a20aa855c08901cd42a61a483471329422e73e81f71c2e0ffa67ac33b0c9236047ce8613012a422a632ccf518c93cee26b8f3aa14f14bc0fe50a58cee07f429783faa0c341844dc4ff185f63fc2851c0b5024606ba0d4c3330351428617f8196a13f07744df509d841e3ef4037818e91a3066c0ce88d0816f136409180b69ddb175c77640bb868202ea7cbc4d7068202d47cb509b83ba31a284cc047050102de05b81b0a12f0cbc30945bd8ab616f284ac34f1505424e12d83310ce53ec62c78fb08c2b0cd430a502d89ee14bc8165067a0ce364a848c1e90509159e2b68566a11f0bfc846c56f04ad422e2bb82849fd30d247f450898be217dc2df5087a102186a6e5cd7d0e42372a166c5c9021a0b3283bcd931cce03fc83b5085a0ca36a478f508186764202841c2f1203e36b2043c1e7010e0962840c7250e563ede8348fb6a0ff074c0ea8250a0fb1c4c32383331b260b04733471186c61c4283dc349150541e613786889d7b1544287471180be1c4475e50778b82360a834c33b20d141d6140906d8a5e41b2839c25f1b42010e141804320e314a40fd506f8b9a383a836c03d03f541ae6be8721037a11e430c50698c9236046c982c71ccd419e1648e66a0cb0ccc0898d92a0c70cec3248d8120c5372e1a78dcaa0c73e746d386129d0319246c9464b80963a02165c64b0d060b2a830ca4505de29b22e9c5d30a1d3a5e143828300863a5a82fc04300820b8282ec00b0271416e6f79046a0b30b9402382e2a0af0d3c0de5055869e06fa6ddc37d026a36ea829c4d5080613342365051a08e00f41704ffd9ffa29b2827c4c7039141362c980bf054507ce0f982e6a09701bc1514fe99fd2186a824c1d703aa0a82772cf33069e3b92823c2e1207207e2822c20b0545410e20c85b2a08340ec037829ea07f13546c14fc18c163f0281ec04100860b9a81dc2a5042a0a7a6e8c4d51ba120ae1958358904f209c41580268267175c26b81329d7340e475c82e0a0730b8429982e4a06f14fc2b150358bb6126a819c07102c140c635086b507ca12ec22641338266360a817c26f0ce540b6128825900ca371a7f6c1291fd940ae1a483589b0712c46c1502989b60722813cd9106b13aee75d865aa04b3644733502389aa0fea810c62f0e51343e1198d0ea01b40345ee8c7b0456329280fcd9d06ad4076196810b1b25406e0308065053d402619e81ef20114066009802502712fa61108be8a02f10dc2f285cf1f95405625a8496a0270e846024fe386763f8a808c33d025e02d40d74c99898e071261acc79186a0a6464c45678ace143a807cb7916ca089c55a500da01a08a41138be4a01b321411e8bd885ab0b54192500b80c60582804c0390501401e1528e5d053d40160328e34a007019410b4449889218427d0c58d1f4140061ef86129fff056c0e14f0b89aa3c2a7fec8a105ea26e27fdc31b05d13fe619786109fef39f41734ff58bae04b41734ff383ca0a127f8c5d503da0b9a7f7c58f05093fb60f582e69fd701142334fe99f6e1caa7f3cdfd092d3f260ec8fc89b973ccc6e581be9fcb36a47ce4fe39b0219247ce86131fc302542bb8e909e2f12fc78b428b8b2616ca0dbc153051502ee05d81b683e307c42ea82e69dff053c77f4fdf9afe06f27eec56f03ca094270cc4b3086238627edcd810c2536560d182b71b29034e19d8fdb1b25034606980d09fb736a47334fd9823a04bc0134fd79b3a0d627eacdd50d223f4e6be8dea9b4702547ce431f86360c4418f8da29fa30c6c18882e281a303440134fcf8232009a7e6c8a114fe05244bd4fcb857216fa3e3c2e305ca011c0fc47c38f861f1c2874fc9856e009a0dbc4d9036d3f1e10480d305453f161508fc5054939966648c71043e32026d1cda31cca0c927e2c06b1c693f0e0f282529f830ae41924fa99f520ba27dfc1f105090e1e02283869f7b01941074fbb83de0a127dcc6fb0b950f4613183d09f6f18c41ab4fb58b8211aa7d9c347037d3ec61a080bb050d3ebe0a181929dbf0cfc76f4fad825a11aa7d5c2f506b53ea618d82889f4f170c71b468f89ee17a233ac68f0ce93e962aa85e89f470cfc1ae4fa1867a07c47cfc25f05053d662cd859d0a1d3c767c78f1c9ca3088c72841ff80aa07fa28fc32f1eb1029e00680a683c7147c0f14f3b88623cea794c41d1e51014e01480529df30cfc77c4dad866636b277bc33d1ded33e602c8cf88cff0d9c33f468186ce1a02217c367085d18860e88620856b074415a425d839e0972714c16b1c513d7e19b8f5e9f0312dc7c04f9d867606b275ec05f1d793cb619c8f2c9d970d047654edf89ae3b7a387c2250e1d09fe297827e9cab14c472a4e7d809639f275fc24d1d7d19de02586769f370d3c6be87211f2a06f42ed814309293e663328e3b05013e5e09881b69f2b0d3c30c4ef38676))) (q (ReplayFast.packedGroup 6 0xfcc1dd83c317350fce81b851107860fcc5e04487840a1a5c37487010a7e121c10c85ff0c86158c1e08a428c87121c2ff82050d2e1ba4380853f1eea190a521c5110a262f341f98bba840b1c0410c853f00aa0812386c60d06420c642ab8e5f053e167a380c48704962d0a153c0f5054e18242448183206519b6306860b06d63af2321c2190ac515263768548890f02ec846439b890e17a216fcbbf075e2afa0afc47f073502ee10c823f2292057c05d8ed305bd118e3868b9b07662eca16fc5f106320c8430584cb099e44fc249914f0bd2155415082df16fa2dac5d68ba7052a28842528a2285bf0eac1d38b6f227644d47154201971a0eac5c440bb82be4524124823f049a0864100913f08c602ec3218b8916d62c745cb82df1b49190e1d08b388177132c267849b007a0c4c18e85351d5e0e0c22d843b08ba0b940fe80bb0c862e4c5bb8b29162238a45e9464386260c74172913f0cda2d9c58c8b89160a2e4423f80ed0c86290c08489168cdb44fc3368b1516d62c0c5ba847f058e290a336c66d164e2bec58e8513058e16d43808e2a8cdb369433686c7161e11fc5d78e2916112c3e70f8a430bc617145874463a27e453c8a88ba71d5e2e245b58b1d176211e470f8b0908c61822100c15f0996133c100849512891c361db83bd17310e6e14a8a20872b2d041de8b3c8403057c8a48249047e08641008b3d166a2d345898b2f076614ec6d28b390d2e116c3748b490a26158a16fc6970a2a1c32100c06706d608fc18e815f229200f410c832109a20c4c26284cf03a6022406d80dd036a024c01380fd128a372429b84f71c5a12c409d82df1eea158c37486972271057e0af83952282057c1cd836b2292092411f824d0c1a182c0e986090a66143c29b8557043208041db8b3884032dbc5c08bc317360a5428a86ed04014506190815f2282155c01e853507061264124839b049a0c4c8aa81a50d9a0a1c8a951559cde454e6eb81fc82bf08fc12491490432057c8a991410996133c8aa85e7092145568a98eaf08ba45528a9cb39229b0e8459d415fa29a3ddc8a9818702be45548ab9159a2b20e9c1d98b96a2b32e941d08b98a2af132c18c80db038d455601e832106260c7429a838308b60b9477381fca2a744fc8a78b3b22a30eac1d38b6f178e44ec02f91351c5d45362f8914f229a45028a7d14f07420eac5cd514f974e0edc5cb514d807a0c8418984c5099e13dc8a68ba7076e0ef45cb8ba51eee3abc0d286cd08d20a1c2eb81fca29b0eac5a0514b834a2f328a4c24d1685451e14a8200a28b156c70e514396da017c5d251418c1a182c0e983690a6a143a89fc53d0a7e2daa89ecbab034a2e9289dcbc1034a2eca89ccb2f16661c3c573513796de2e043878af29eeb14542898ba28dbb152c10d8cf90dba3dd289ac5110dd9309e13981e09847308c1d083ab1849308e61183b7184d44ce376870e983b09cc60e51318d261a5437ec6491b021a94342c1411ccd13be235843108de119425f8ef488df018c01d846e89cf0bdc34284ef0d2e139a277c6870d0a1bf434b84eea25f33e47b386390cd537c66f88e2aa25b02c41ff4e9984e6077a277c5cb09de3a62895cfd71ae544a624f84e0a1fb43f4791512781fe11aa892c4d508c9417600b905c9f530cf40f28fa89c633e4471881bca2470cbc1a484e30d9e1b4436d87211b0218c4791861106ae176c2e082ed0c1144860ee8c7088a33c7c2e4845084270ccc6c9406b80d6084a88fc7050bc53f7617d8fdc814f067c0534fed85f23fb277fc11b1dfd3b8e1a68ee283c700d40f14efd86823bf2321c05f0c85447625784ab114d344e1968d128f6f204c86187b69bbb377427049bd894a26f288dc349068a2892872c36b03aa439288ccd4f1aba300660083b3181d445e19c8610a22b0cdc0d65113894a2a52810d0211ae544466f488ea9fb70cbc7ed4ff5896a36e2746c2fd1fe9005600a800b017920c625284ab1061398e0ea8e629a4b3d7c4f54d13a03e06b2684c1191d192fa65f48d1304462fd25f4c23717d12fbe5f78d09044e3492887c45d204544366d48de8a2170d1c7c24ef38c923e7404a833d050e0c6c7795109855e37526bdcef31f3a0c6c6bd4df7868e37da883c6d109c5395672a8fd087f3157c287438787f20e1a882c2b9211143ae6a790eaa2070cb46f350eb980243ac60750d9a1b211b2880c4cd098611a287fc3371b2543f685f87288c8b191427150fb824a0662876c1d321d943e61a48ddea1ef003c15b8121208d33fe21a8cfea1eb2f6c64a822b18f1174615c85d0a1e70eec6a950f1812a43be19681ac9a9f353c6ab83a31ac143b60eb8282a1d70e846034d4f875e0eec6a7502b865e40aa874ceaf07fd439e0a184969d1b10e474650e58abe3d6a615c27304e230aa685cbf1044e342a292c5250a520b8a870d0e10701438e87188a7094e2a32871c4ad093e22a2870c33f025e01140d74fd9867e3f2417282e303a63f6286fc4d907f543761978f60a1b7050c7a4424f83a6093a86cc66505cd435e1c180110a1d417e82f80bca1ab253c7af88c8a1a702b40134cff856e33fa4d3c34b134d3a3615b8e8ca1a30c6c18890508ba3174470750cf9cfa119c16f84648f1b1e341568788a19b331c66883b319593f3e0208fce849f07541274d5d9aba358c1d78c0aa197) (q (ReplayFast.packedGroup 6 0x2c6458d83a317ca332406d8c3f18321bfc019839f004a006c00980211ece18e434d83790da21394211882686f3360457b8e670a3a0de237fc3e10cc316bc66a444b86d62c6465c8b1b197a0eec5f083b719760dac00d80130be218142fb8cc5193e330c330808b1c8e12dc6298c8f089608e43ce46618b6a14ec28a81a706d608643308c6f047e323c63f851506d6036c8998c3a8cc30dac0128013006e0b142ba86610dfe392c2e58e0d18a52c6e1b58b1b0b6232e258dcb1b073e18042d88cc696370da42d88caa96330dac1b48b170c022c6465483a519592c661d8839d19752c5e1b58369162b2c5465483a7195d2c561ce83b319792c4e1dd90128f870ec41cf8c048a17141c28184fd004a006c009850b00422c4c4138b150e3a18bc7c88f5f01fe1f0c19e81e51ff6366258ac5070a0613f42858f6f1bd215dc7f987c296270db41b4836f09aa11b420180ff0aee2be657c8f90962344347af4b0f8b6e1a063408fb89617073c0e88672960f0f2c7844b0386920d5a57dc33b0c9236048008f9c95f336a47b74af78c9236047c8844b1ccd034e2e080ff01a52bd632884bc95e715dc04a8aef9fca3dba576cbe917dd2bae266902295d330a463882711a652b8e7438ad18b5a0a12035c28d052e0a54625806b1a352aae0328e448f2f093c3cb44779556334466383a7197511d623a8c5f08f2331223ac47708ea318a55ec40b1885290e1188a42955f12dc2354aab955633241d58cb895570ef41d28cbc94871c441198d268e2335241168d348e1b192c2eb8eae8ce30cec6cf8f6e8c870154111863e8bc310245c245bd8c0a2e9a2a7c18d0115101614a84048a530a3414a8e9f156511fe6fe870c888f08945974207840e2d9c11c8b64840f08a41128b78840b0c8418c806501b640ec7de40bb801e002c0b04073808e3a9a027c205088e02ec3258eaf00e6013c1038e4316762abc1d68b40888f01cc0278b3b155e0e8c59c42078626131418e84cf0bae3dcc23442059686013c039815f96760ebc55740eb9c0a2af41d78ba480e703ac030804f02be006c306860b03a601cc8ac8207174a2bc45d48529040a143a103c0eb009e057c03991590036183430581d3040e14a4154c5650a1d08162a6840d1759057e02780bb06420c4c06e8b3b02be0e8459c8e7d034a0a1a0afc04f01d6018403280630176037459d831906420a7c00d860d0c160c4c26584cf03a6057c5918b171d7e14a4143850f034a153c2a68b1b09360e7c10286071641057e59d860d0c16074c0af8b7115d214a4287854d08222dca0afcb3b06320c8414f860d0c16132c26781d305522bd457585290a1e153c2a6849b15f2057c57b42a99676183430581d3168614a4287854d08222d1a102c205164a1044571420585522ba4576820515f10aa61548b7716e611fc14b8a20855310445c78bd1040b088423f89b681d700f402780bb06420c4c04580eb06d213f40fc81fb055203741438205229e16b45df8ba9073e2e72102c08b06260c7410285fb168645341b48b3885530c4c18e832322b208142fd82999752081e5ce839d176903ae05d803d01160c842688313063a03ac14c82a90b7a081c32542a989a20c8405d803d01d60a6400e808b009e0c4c18e81d30646391c0c682a91e323ae40fa42a9817600f4045804f09a20c8407582990646063472391590c1a182c189831d03a6024c06482a91e6a414481c82690a1e111c59c839d1675111e5da8b7f17162db48a1854d044218fc5dc429981ba036c04940eb817600f40458167009e183419084d10c160c4c2658319098a0c7426781d3004e03ac14c85bd01ba036c15482bb219203f40c29051207240ec143850f213a06948a78447174e2efc5c08ad717362bcc5c68b6f0a9a42f4019808d0442073438844478bc22dac5698af1172e2c240e6805906c2111c08a45e1873e2b445778b6916f62c1c5c3802f011a073414982210e2116f605d803d0116013c26284cf0646192c7828eae87230ef41d28ba886470c8c1c88ba7073a2eca1c8c3b1073e2e92191cb9717320e945cd42a981760c8418981f503f614bc14342999c4a391c07e404f809e2ce4039c0bb06420c4c039420788b60812039ce7d1dce1992027c36b0c1a0c84268860b0646132c18c84c503a60d842f08515077601cc1fc85bd0a1e14dc2ab8643009e01b4033839105522aac5598ac9158a0a640e68a21144a081c2ca85dd1c9d190e2f083bb03a601cc1fc83b70766190c305860d06d6143c2ab80bb0ab72b14559832106320a8455a82250ab5190e0e9860b0c1a0dac28785570a6e0fe405d832109a20c74267803d011607e413486431c4a391c0c680fd004e3c6404980db128a2dfc5b68b1f16162e2c23882251c3d190e5d98bc301b62bcc5c08b6f0a67089427ac0590c7d0816723818d05c901ce2f083b7077614cc29784f70a2a0d8470e8e93009e01cc0338ab3157e2b0c5638aab0a7e1c345628571053213d41028ac889eb07342da84f50ce2081a2f0cb4303a614a4336455b852a26921cdc5710bc10816305855b073502ee1028dfd01762cea1fcc60d0c160dac1fc40bb8176190c5574701952a16645154643875e08141208b42890f011c7584205965e02ec1028aae87e72af41de8abe840b081434b86e90e02086424383f30a230f0c1e08bb287e7) (ReplayFast.packedGroup 6 0x18a43094b2584ee09c469b4b21809e31c41398b7e963f0c8458f481b874e0f045fe436d86da20223bcc427021a11423adc22f043608c45f645079b460392281cd07043e34a2254c19b06150db6592881b101e164c281850706a22c841b684db0951141e87c8ddf069e1de21b6c81b101e0db42c984dd0d9e141c39084db0eb52c9e044908e964b206c40785a906da164c1b48cab21f21e7403d481b86da1f02283c5930d9e1b4439086a70c36185c18483491026206c1e58f7b0825140e28385030b3d0db61b683690dc216a42d090de964702fc7724187819e061a590c0cf038d1e6e04a80e48f171e2c79f879a963f013c141475b9bba3ccc58f403380661d6a58fc3490ef12c7619b827503592c66027832106260a0a57bc32f1bc92b8e8858d7f1ec1290e58b836b06d220e66558cb9074233223dcc3410f7120d61d78bfe90631a8c36a48278716104a221c4430d591fb66f183568fb31074271471194861c423e0c41d0ff51ef62eb84b71f591ee60578da08f4707741588cea8f3f009400983410f3d0ff61b6836909b2108c05883fc8f3f02bc2e9813d035d1e7625b80368f23136479c476587462f923abc32f1e211d5619a8d9b1e3d1d167bf8ef68e630bec0f282e68e5b36c427246ff8da21a8478346f18286176c24b46e180661d92337c6d11b023c7a330c83109c118e678f87d88bfb0f2c7aa45218462086c69044a98a421d5c25488388a4312942578754806f00dc31c83a50bfa198458d85208cc300dc31c83ab0bfa0da42d88cae8c730da42fe836b195117f601b839f076e0ec41b58b1b1979146e28d8c268a430dac1b485211aa20ef46a6452187560e946aa4037806e15bc330444b86a23d3a03dc81306e6205a01bc52109fa004c01b81fb0036112c045866105fa01ec0fc85fd0c72037406d85a715c619bc34dc221194519be6918411188d18e62fe80130036112c0458167006e01ec27e81fb0a060bf4337839d1a8e38d41108d1e8bfb004c00d844b0116059c01b807b09fa07ec28182fd0cde0e7434d85fd0cc201ec2d386388d37004c00d844b0116059c01b807b0cc213f40fd82fd0cde0e740fc826900be18fc34d8d470b4e352a34dc0130036112c27e803703f6022c0b382bb1be119be27e801303f6140c15d801b06d2350c71a8d1b044237c2330c369195a14841d08cd08a430dac65d407b86d60da403d86611a6101ee225836b06d234c403d80db0b4e31242088d3c806f0dac65d8369006e1484330cd39074234aa290c03706d2198403d844b06d203742d68423050a308469585211a75198601b844b0cc203742d690ba8cc30da403dcd33073a34aa01bc0370b560da4668806b874232b201bc44b06d200dc03580dd050a19843c5807b19a119861b583690cc20e8461182751ab1198668082731ad900de01b85a70cc219bc1ce8cc68cdf0da467d8d591aa609cc3c58e8f0f3610843cf46618036140c1b583690cc20e74370821b0d351986281801b18e2086c2fece351a3d00de2258369006e01ec330866f01ba0a142fe466f8c0619bc1ce8c71045a351a337ccfb045a350a2fec50306d200dc03d86610036112c06d84230cde086c2fe869b9c6a346a337cd05082231122fec21b045a17f4139866384e230ba2fec5030036112c1b583690f720e2c1b987c10f7a13bc71a85fd1a2d198622583690b66355c6808d6d01ba108c1398285185a14861f087b880f70e841188cfa80d701ac6a983a11ac501ae1d3839d1aad00de22580370b66106406e8423050a1e6c3c58f3f0f3d00de396835f06d218e42fa86030bde1e7c330803719f635640358d530a3609cc15984211c7e1bc433d40378a860e746388d651ad2351c6b580370a4215c42ba85b500f519866b3839d1ab518e600d844b0a06036c3d18e3505461e4485e8599189917ae72d844e8a3b353c1d683c307723542285c39f0756300a22fc38b0e01112e1b4844b08be0eb4275c39f17bd12461db8c0888bf112c22f836b06d20ee4654445f86d62f82225c36b06d20de66568cbb07462f8a0e5c4b51c35062e2f58490830f0d440e340338a060dac1b48b19163600cc6548cab195e0ebc1d58bdf195a0de40c584e50da219246c08f911cce3dbc2e081cb031a061c64e8c5d1c5231f4802836900660dac6548b19163632bc1d5818b09ca1b443248f91075e2f7c6568cab06f236047b78e670b82072c0c68c9d030e31747148c7d058e03fc11f8c8d19ea0b9c13a87ac839715dc01780ff012a0da41b58ca906be006c009808b01b6323461c827500b6023431c81cb0c46040c08087451f521cf20e5c1cd039614720c5c37900660da41b58ca916322c6c65783ab195a0ebc5ef8cab06be006c009873101b6323461c805b011a112c04587570c72062c628802f09d5062e009801b06d200cc1b58ca916322c6c65783af17be0eac656818b191a112c04587ed06f202540d3901908be142a31cc66f0cc61c3c75a851d98fa08fc636444b86d206340448c9d04721e7a0c5c03306d20dac6548b19163632bc1d58cad075e2f7c0d382bb210a20d40c5844b18a1062e0128013031604da225c109096e1d5a1bcc03306d20dac6548b19163632bc1d78bdf1956037460a403396322c6c22583a3074233245f280dd16322c6c22583a11832332464a803304ea1982019c44b0742)))) (q (q (ReplayFast.packedGroup 6 0x2ada07ac04f06260c7407a401f968600040278313063a007c07ac5f505c5007e0008b43027a18042fa8313098a133c00f8527007e33dc1c2846902fe3df46c6401f80260c4c30580f5009e183419084d1098a16ac2d8856b0ade159414183fb064611bc287820506ba007c865413d800218042f783f281eb180415d85f5059200ec18984c5099e17bc1f9817f01ea363409e8f7d19ee11921f9c013099e132c24a86d706320714027860d0642182c2d285b10ad615bc2b28fc5200a143c704801f01aa1be41f985e116f90fce00287948593013c1648b5316c20b1c58043238f5219b419142c99c060b141648b04840b013c3788b51159e09dc5c141cd8aa6091c8024005845a086c5b340018002180c5a14001840a2ccc00084470bf217cc30283910786118c5e38b6f08fe14ec5e186ed080900061028b33000a180c1f9847f088e013c2fc85f3072214a406e800115c22ddc3ad8b62800311fc1c8832106320a84223804f0a76158c37580010cba14445a740018a760c84189804f05020e4423f86eb0dd2197434b85af0de219ec0e68eb503c22b7c0008dfa839b07340278b5f16c20a542b885b50f4e38da33dc04f16ba3ad406e8adc8a530e4419083190542111c0278ab304a62b245628ac7039a14fc29485b50ac61e3c3758e370b5e15c456143f39666081400285f90c0a0e441f9913f088e013c3818b570ac61bac32e867a8e0744fc223804f09a2132c26284cf07562d642b186eb0dd2197434b8eb5226e035c56b46e1809e2d64139913b229d19ee75a80dd15a5144675a8acc840b00141028dfd0a220fca2dec7030bc514466fe846287e70fcc55d446387860ebc2de43f387561cca102c24304090e4602785170a262d8214cc51107e500160028b328407456414c40058c0613142678463040600fc1c88e3b1e261bdc1eb85a1000a090c0328aab0116063431fc5f908d1001626884cb098a133c0028adb15aa0ef439e4005809e1df40028c7116b60ef439740058dc200c4138878116e20a5431f82b3000a3dac33d4781965e3ad432d86970a72451a3bec04f17922d7c5b982310a2e1d6e75a853f1ced1b86118821b16e10e46301846304061d6c3be806700ca1e2c10d83210632018414f84cb00c61e04267807f0c0a0e4424989970dc20a4c578475b8c0618143ad478b96e22dac1d38b6c8eb73a2c23b43918eb609cc1c88bc08407180c10180eb176a2b041d48ba88f07013c55882731585080e301820308c51d6e5908bb68407080c2d98e5f01cd1bc6027875b0de22d723adc27304e22b72101c781009e1834305852d1c7616442d090e504a6080c3ad8c7115aa2ee45b682950a851d6e190831905421e0c112875a8f070f04559475b809e1d6c3c183c115611e0e13883c115511d6e4cb83c1052a2b12101c04f16b62b0456d8bc916e21d6c13882028f03013c1908313050238ec58f44638c06118c5a1477d809e2cb239ec60515ad1cce3028abe88c71814231472f8c0a2d62378c27515951b964d2899b052a1b922f0c5e116fd1b960278b5f04e62f2a370c38b133d198629883f88cb30bc4571463986360c441704543846209c472444fd8026028c86943e1802602a437243dda1c613f21edc3dd07c230a41ed8c2487c30f7c1f08d5287bb359461783dd1ab113f65478a93094622aa1fed0f507fa2f941118c8487fb08ec1128bd886d70bbc1b4c2b106b50d7e77186591bd500de23e8033881e39aa009c36b002600dc25a84b709fa1b3c1af878300660dac3c083fd06d21df21afc0130fea203c27e86cf0e423c8c1a4861b0da236046be816706be06740df8d7100ae0cbc7fc86130b6a1464207800708fa1ab227ec013006e12dc25a866110110dae1b5879d0025123e15a868886d71b8401b849d101213843688d810c0a17dc3008a4306d618e43ff436b8026363c7988ef9097e0c5406c81c686d3109c1b5836906e60e2c5ca8f1a88a70d2457b439b869200921b7c4e50d9e0db63908ee283fb37b4368417d819e0d446de407b865201ea0aecd7d0e4235c43788f2280f70bc41ab40258b323772010c3511dad006e26d818680271b84404817d006e127427e80250036004c1b4802107fa1f040ae8817102601ec26e81fd0da20d04057879f0d421ad40d780ff089e114c25d85c107c615dc1428ee11b4201cc04587991cc62bb20aec809006e05f425c86e107fa1f04238836d06d60d7c1b4815d0e6620dc4168373163632a46598cab0be217dc65785430b5e32dc65a8513196216d41cd415d901205f401b84b90dc20ff43e0849d09ba1b3c3908f230692186c3688d8108e205742a0835f065e184430985b50ae214642f18ee30e0a1cbc71b415d901200dc0be84b90dc20ff43e08025093a137436787211e46176c1b5801b06de123c25f849b030e0572247c809006e1b841fe87c1093a13743688d811d961fec6f487b082fb00dc37085d309ae3b7c404836906de17dc23680ff07fa05f40fec037093a1eda0bec809006e12743008b1709ca1b4c2478605002613f40fe83fd0e7a1e2c0be82f10f5a3cfc3f0478b806e127403b807904b21e2a5b2c32d16052d0605f8b40968f30f4665841119712d066438c348e9f02bc140473d8e9e3cfc39e46e3869e3e12281c6e30a0608b4118821b1a31140e281821d1a1d2ca66e58d868c53) (q (ReplayFast.packedGroup 6 0x94c399851f0f5e13fc00881d30e5e02c406e8383095e1814866472f84ee1cba399c3450ace19843e7472f982209cc60945538cc21d02166c553060e0b32383d02506ad1c0e196901f20391bc682a904d1e651b9620c80e28cc307540eb83510cc11b86194832b0f511b5e2b785b28c1b15dc28f460b895a1382086c10d0c1a1d42086c10d0c161f9233dc7d70fe20bc43a3466d8e4a3b8a330c0cf053d18ce67282251a0118363a181130e69182e084876886f335d438a4005800a0de22f0c41118710fbe17f83ee8b9b0db438a45bd85fe093a2b9c2ed0a75093e044824e8acf0d1c1a487868ab70d242a9cf1f1b2201ea086c10b021a1d7a2a4c19d07963aaa29dc56f20fd04e6008802303b2074c17182e10bae04e2298c5310a7509de13b827518d114ee0ea81d318d631ec10d8c8a8a6307540e990c518f10a261528289053d14ae28e91190f8614a62858bfc8a230a9482480d08a1f3d940de45018f7a199474644eb847e401225dc3e50976113a268c345055a36720a4c149094e3d22267c351019e0702262c58108ad123607a8de8891703d478f447f8872056424a401d803a005c1894463894e13821e3c41f07160f1a22bc32f1e1a0d62223c6491b0241da202c4691ed211921b6c36d0d210fee6be8d7087f30ca484143f38c9236047c88d970c210fbe044819884fb0d247c1427b84f609f4192409d8aea16d42de865a811f09d404e4013811e010400943d5838e0e5618681b4872301b46e643818e1e18cc028432387fe19dc63841159f2204547ce431f884e1202009c0131b090c7600990d68627004c7ec42df80263f22164c0131f9d0aa600985cc836f004c0db40d18026034214cc013063d0a26009857284ab004c56c422f80263c9a116c0131eb108760098f56840f004c6df420580263d6a0bfc0131b81057e0098f18827b004c78e40eb8026382a01fc0130a1d009e0098026803f372428083d4801b37246e68501091a122c1f7838306fe00341ea8456800b00142758be0800b0ee41d68ca88003007c2f8813d0002001401f8207003e15840278313063a09440af8b2f01d60184723822e81d714fc103804f01d6397c0bf83c118e22ef428b854882ff013c2b082510ab5057e01f8b2f0002013c01f80050ac209441038319009e0c841898b330b5216bc15082830dc904f60008005007e007c2fb83910be2081c5978ae7169a14fc02c86ed1c5d00fe0278001003e17dc09e815f000a00fc6fe8204807f001400f85f7072217c42d485af02fe00fc10c85630dd619740278b33165a3a645a2403f80ca00fc107415f9bfa057a102cb3b074e2cf201fcdfd007e057a101c42708a1057e0af8004807f004c18c821d063a007c2fb81d50642133c0328e471cba0a941018e39007e03f4720420386261314032801f1c8e0004164804f063a0b8c0028dfd0ac2133c23682050b5e080a102c313098a00142b0804f0642134414185b301ba081420189e313c20dcc59c421d80020014105821d06420c64152822d002600146fe860b0c1a075428785610b6614b4101422d8ac2013c06d8258843b37f473685a916762cf42058ae6840300fc1c0417f8a7614e45e8413d82fe2cb207ac36d0e25007e00f800505120004002801f040203d42e0804f0a2604f45ac8233043a37f45d3853d1cee2e9c1d3856105be013c5ac81df0dc22e0209ec20101ea1704027851307860eac1de8dfd16ae04f455d8ba5046606945d585a9175a14e436c86eb0cba077c1398b7c840337f410040f583aa03d45c6820117220edc1fc8531170d03d611680f503aa09541d583bd076e0aa414c8323072a0fe489e914e872b14c42958b9e86472eec8a58ba285530edc1d581d505520fe4191853108fe2f3a191c47f17410aa6009860d0c16453c5d78bad0a621c1a14cc2550756013c29c8dfd229e2ebc5ab8ce104662c2436c8dcf1be509565e28255051337f48a742558026013c5ac82330a2e0754306860b0a6233842878b0d0a6e39e2116c1d507860ebc1dd8bc5174e19845cd40f583aa2afc56383ab076e2aec3308ab8803f00142b08001009e0c84189831d040e08b412a829901ea007c1918ab1157e2b1c1db8ab90a6233842d786cd05c22ab45618aa905120aa2191c04f0642134418984cb098a0c7426783c307762d645e28b9b0a6233842d786cd05c22c345e0828915ae0aa61618277133103d65c683c3156d007e027831d06261704171856104aa007c55882c501e9007e027831d0626170417183c316b2087400f422d800a0004116422f85c22cb459a8aff058626aa116c04f0ac20944103832106260e5459980dd0b5e0a04378899a827b08741d5813c843b2e341628bc482ff2cd41628b48827b2ebc1628b88803f2e3400f8b6e81eb013c5588ab71566007e10e89aa800b2d0c00f86010c16000407a85f5009e1834190831302fe00142938523050604f45c08ab507722dea09ec04f045a08bc09e82a916b20ee45aa42a9855209cc5e083b9173d0aa64cc82c517460ee45e2422f845a013c55b8ab10f063db4563422d809e08bc55b822d15610016305860d02fe013c19083130632169415481d5209216ac141832307e600141178ab087e71e343cb432383aa403c3ca42a98026182c30682a8845f013c117823716a505fe009824f0acd04f65c68b870772) (ReplayFast.packedGroup 6 0x329a01ac02918ee0034621805319b22d2c5a68be7006a33141e083c31d5e19946678cd308b20fb42418390806b2f9c02983af19b100a60068c4300a600a45f3802b191233641d78f63198900a60158c8919b208c4014865d0dd63d8c0368cc480533ad422a400d801a31dc0158c8900a633641188c59006a00a466d851b0cba1bac0298cd900ca01b628b853d0ac500a60068c77005632240298cd918b200d4014829719ba156414682310a2e14b471d8c1b011a09c40f083d70706002c6e34029805632242a18c1b005201966fe8cc4805314f411885171c76336c73b851a801b02fc0298cd918b214d4036802f0052306c5f3806519120a4c38786970dd20034662840b0d9a333a036c06d17ce0694032c23f00ca36cc0f141a580da2f9c29a80bf00a6336464482930e1e19a434b86370dd20034662840b199e069433286cd19b60f5c60d808d011d00360298cd91912089429f853500962d2c5a68499072e019c2ab866519ba0a8c11d824b0ac614e42898cdb001a337a125cca71912014c66c8c5918c605ac714887d19be116c0c9423b80ce092474481f903f633fc07582d71dcd01b629a804b00a6336462c8b4b169a01b40b4817718c6334c1e08ccf075e0fc466284851d85078e71a8cc50ab2078a036c23b070232246fe83af1989014e62c806d1886326c2048cc50dbe2f9c0148ea5191200ac1118c770096189c75780710876318c0b480ed03fe014c6538635049618f472c9070881301b462184090732333a204c06d15790e662d381e388223372036c1e300c201b45f38cc5075a0e620f1c1e30733180466942958a9e329a0f1c627198a078c1d68be683c71b7c66284090b4a337202cc4f5194d01560158c9a806312cc1c8402b806233140158be70dbe336402a8c431cbe337414a80d70a86306a02ac02b17ce00c46628055196e1b7c66c821b05261c3c2a1866b183619f471d82b304e6336a02ac02b17ce0154621805901b6333a02cc031198a00ac5f3806700b101560158be7006233140338055199e01661d9862719b101560158be700aa037460d405580b200ac5f38031198a086c760865b0d2e37ec7308cdc8057078c66c8055196e00ac0188cc508c20e620f1c055077632da02ac0550062331410d81e319b2152c6fd870f19ba397c621454b805619a432e8eb50a36306c71d8cda83c700c466281e307333a8462141e38732334c1df81e3199d0e660188cc50aa200ac1cc8c6303fe181c65344618436118428d8cdb077633642d683b5199d13d63038cd288c3015432d86971bf61c3c66e8cd9076a169c66741e3806233147508c4304363ab460d827109ea1cd2018c6dd00622f9c01583a907460eb46678cb719a6390c62c860717ce329c0ba85a71ca23372018c031196e0e74230405f8cba15d42fd8cde80631b742a5805f043600c466783a519a6116c7218cdf18b23aec0f147358b4e337236eccd9075e0e9c5f384618062333a22ac0d7183500c62a5821b01ba036c60d8c4304e200c467c912f0dba19a41eb8cb70cba33dc2308cd8881310242088ccf01b6310a1cac1c3038212fc1ca43f187060e141f883ed08aa134a1c3c45d070d0536076816b02991c4601e8e9c8dc33c7c466447788ee36b236cc349210d19ee32583fe8cc31c446384659865a37922dec32d0d221a4c6be86491ae205b46c945ab964a307a2c4c423225915ce7c78efc863f127c18f427b809e09ea2b3c3290cb1142e1d6850a8a770ecc58945398a721b6223fc4db08fd0076007801c8487090c55544878302121a14cc31705310f462c483d08a470ccc83343218a4640b2170c4b71e090b0e76f90e0857f0bf4776429986420a62150c25f1f610a467468e7d0f790a3e3f684e0849f0d1c4d341d99fa61b3a09cc0b31fdd043609c87af03ae074c08690ed050a35e419383410fe21f5c04a87610f9e0d14689819b012a07540e98f9d0c8e194438f8e67057e0b14344828f18cd043609c87af0fe21f3c0eb81d30a060d143b0832d033615dc0ea81d31ede19c4389871d05da18bc0868f910fae0af41618689051e0a442d08ce8827304e43d781d303ae140c33087670eea07540e98cf50e4a1954378881e82731ebc0ec81d703a6140c3b08139065a074c3308cf50d26159c1ab413983a6075c281867b05da0cf409c41d98f5e07540e982a10cc215cc2b3853b05da093c3b581d90f420b8484086f08a770cb40e9853b06ad15ce0e981d70a061d822a9cfdb0d250a860eb81d30a060a841968760854319843b982a1101514ee67a86928a070d043a742a183aa074c1508023061a0bb487685ab0a05008e0118f60854307540eb82a1053e164c59141e1806237d40f0450d968230d462082951865017602e8dfb1c42335a284c32d225514161a48de689ff168c15144778c921b44231431d894a1382170ccf50ca907663c98789021b0cf40ec81d305c6034c17040238d2235f439086f0803315dc84b40118b7a154c29d8023002204dc27f85730dc215bc00c810d070a315c62883b718a90066284850509fe0064286846b063a108c26a8d831b7211da370c6050c0241fa2b9c5f50bf241fa2a9c5530a770bec29d4553900a1b843eb87350e761cf484b871f0c62154c2b983568aa70d1c1a285530e711cf60e985810e5e02c43a6473583aa074c178856f20fe))) (q (ReplayFast.packedGroup 6 0x90e12182451029090e26b824310020d9c1b28e6b060a18a4122877709b609e440880b100ba0f5213cc5810ba61ed2122c36706ca39ac18284e10da2360430883091f0613cc27884e9048a38cc2e542059b8a3d0404a82050f7d09c621180e2849b0d841b385eb09c108d621c8159023a338a0fcc763049a08d40fc8dc503663d04187830d0152027c123809506c20d9c1b2827110521e143e2819d0b021ab434f83e884e3090c14a42479dfe092c120c10d038107e611a824d03f20aa407f836106ce0d943fe844f0d661ae435d86a3048e025405782710ef609043b64271815e025414a827104f220a2123c807024a045c09180ff06c60c7c0a18247058b092c1ca42a986ce0d8c15488330efe208414a81af00a60d040a187bb09021afc6f442a9855220a43c282c504f22072162c36106ce3cc40d787eb068217243e2844d1bfe3cb213cc36106ca0254054809f015e04343e284cf0b021f541f4867504f10aa61b38363052a3cc40d7834105521af4240814300a6089c3b842a986c20d9c35a8d81089a17243ef8de90f550a5604a80a9013e02bc13d810d099e1fe41b082050f4e1f243648edd1dc508161b08365040909ee1b083650eda08143bd41f9849a08d40ce836106ce0d940fc8f311f1e0254356869f04861f14120882884e30d841b287b5048220420fcc19d048620cc0fc87ea849b08d426c8f790162363c3c880b7022e08ec126878510661fac0ce81f8849b03fc1218246847706d4186824b03820f540a9823b0219092e06580c7004d091e1b3877f08a21dc20fcc36106ce0d942e481f8846b08d43a4424386ce0d940ce8e6a847b0cbc121423588e2201c11e87f306c20d9c1b2832f1cd6090c11a8b37167e05ac22e8afc848b0ca4178824386ce0d9414783091cd509062c083e8847b201c1b18367090218ac36984e0847713240eb405d8196017211ccd9f1bd108d625c8b3e84673ccc118c40d20a90176063805d0f2108be030802706fa119a116c63116c9089e1b083671e3e1724700421d9c36124c2f38e1c840f0cb417883531b5908166f485810e361a8c1f441ff8d5e0f920fccedb0d6107a60f4856d04b1078e290863283c31b8446241df9e3e1c74352860a83af05fc6e9809283ab30ac2d541d39fae06b20e6cf93095a1cb20dbc32b0a0906962df8e0f098213342008eb2805b08fc3884011802200b2015c0110055004e008801282ff00441f0417b802213f20afc0110591043600881b681a300440684073802208ba036c01104590196008821c80c30044103405f8022081202ec01102fd0166008815e807f004401f40278022009a02ac27b03f101462bb828a8023004402a87f100a214c202ac01103aa074c3018c7480a706bc0d8830d097e0712028c01105620432008c1d700a2074c281879500221fc2028c7610fe21e54028832d03a6014c1ac869319ea0042029c10d04d20042028c7330fe1012e31d86f4806b0cfc7be40319dd23c7a016c2a90057135c0bf8d82805303b402b861c801b326c014802d19b2003465b83bb17ce0e846628067076e00c46694029805a33640068cb70742331401485150dda00b466c800d196e0eec5f383a1198a00ac63b8c9b1cc20edc66980350912318c02e8c890abe13aa01ac02d19b2003465b83bb17ce0e844a28cc48057003465b802d19b20ecc66783bb17ce037460d8c9b005a33640068cb707762f9c1d08cc51cc2337428a8e9b005609c432f8c890cfa157c2a28e1d188500a60168cd90a7e00a2018c231006200f463b402d806a00b45f3800d196e012c669839f0dbe331201ac02d17ce00d402a8c88809700b45f3804b18ee00f42048cc500ce15447fa808a805b003465b83b900b2003465b802d006a32241d183b9198a334c71e8ea118c6326c0ff8c428097014c01ac00d196e00d410c8247048209145f38c77194e00b41d183b9198a334c71e8ea118c6310c0b7805100be18d201ace83006a039c01a8c430732019201ace8317ce003465b8ea107463312006c04b17ce00d466c800d039a3222006cc9b00c2003401a8cd91c86334c0258be700da11bc23a8497005631dc7548ca7044226da036c03519b2012c5f38055849a0152030c04b17ce1b7c01a8cd8809700d466c806118c6012c7518cc480c3003401a8cd91c86334c03083ad19890186006803519b2390c0308c771d5201dc0a1819719a6329c0bd85270092189c7528cf119c20e1400b8c8919be10ec11384e7057619dc327813680c300d466c804b198a3a94029404b801a00d466c8e43075a334a01ac061001a338466f804b006a144c024845d1bc23abc7898c9b07ae31dc66d8273058a077c32f865d0de61bac276858280ab015463b406180960bb42b0800d19c21822025c00d194e018463b8eaf009611741248cd307862f9a030cca700c22f9c30283c319a50186006824300a701546444035801a086401a8ca7009631dc11a821f17ce090c644404b8a6a01ca01ac219001a012411e823304522f9c63b8c890e2214d4757812d03f500360068c9a805337f4644400d8052331401a800d1886014c66c80db074e333a018c21904720a52014c035005231dc0068c4300a6336462c83970abe322411280db199e00c41de8cd2806314d41cb855f1912126429b8061009600c41c8808b08e212241248c631c3e) (q (ReplayFast.packedGroup 6 0x1a9c39083cb1ebe35cc80e89db0f4a040487c90fd1eaa102484b85950b7619fc31b446189620fc2163c345065e0e546f382ad13e903be23882c701de23d43ec86d11b02192436783cb08e2066c6b9901d1b5a16da077c8410e7e22240cd83cb21f243f43ec85950b2e1b3c36886ad0c9236042dd8d73212e3fe4077857d088a1182163c2c7068a0f2c1ca87d90d9e1b4436d8d810c62073403d85bf11c6243c84b8ff90aee157a2dfc07b1b021924238819b1ae640742dbc101212e3fe4356857d161d134e19e8482858f0d141ca87d9109e1b4436d832f0c9236043188de71ae643bc84b8ff906ae0abc07f80950aee1704163886b1f52225a1eac86d1622210211ac2ed090507361578faa833f0d14156882a803f067c1ea801f046a29ba0cfc3d5039a299c238819f0876137a0cfc19f095a134a0e6c471144e1f4447b83cb033628bc3ec81cd0d9e1b4439086a70d5a19246c084091f22399c7b781010b6e14642bc84618cfe118226fc3cb0fb21b3c36887210c923604771892503363dbc7338f911b5a1ab42be85b702021a020cfc19f1521134e26f86d10c921b3c3908ee30b7d0f5643f88ad033f0d342cc8dde831701940e2402b80b2039200fc4db033e10c426b84b10002134c04880c70196007c0c5802a8123135c26d809101520f5211ac12f046a3b8c39486a5223a137211aca29142a12b4018403b8076037a097c4db046a04bc054809f049601940e1412f89b608d409782c500ca092c0a846378afa118231ac8a510fe216c1d188ac825f0cfc09781ae82a3071c18b815107a918ce80b85d5007d18ae19a81628c4f17cc30284968c4b0cbc14744958be6181424a45398da2120e6c08482844314e411044839df6120a311c6651f320a0a30fcc830d36324a30ec4bf1c4d08de18d80fd01d5088e7598e54843f018c0338ef483c7078c6778d0d043e34e2021c043050d08861118d0b046e0882114ccc9194208a464046158caa35f43248d810d9e1a12301c1e51fa2366210bcdb5042e125a2fdc1df143d17de2558882844308845f540a5804e029404945eb87961b246d383e28bcf0f0c1db8bfe8aeb0cec2ba45bf952224947c988ac8b5713b428045758e4a1bf4394456d8c1636c47c943f185f60fc20abc5d902ad158e1a4897c8abf170477044158796107420a4559818a42d20f0cdaf03c115461a485508aa711ac33282848aa341a41ab454f9d5e0a122a5c4ab113908760aa84db0439151e36886db0c6212622a2c32f06ad14fe29f854507421d922a2ccbd07762f8229fcca9195e0ebc5ef453d855e3f52111cbf91a2a088c69345398b62403229bc0c5215914d60f28d788a43148479d453189823a52293c41d216914867818e188a370d2403d42d58bee1814172404f809e0b5228bcf470a7620d46a6451586920d3450d451181d6024a282c37b114510de21b849486f70bc4523415786f644920a8c4c3012502d60ab8150814b029405a44fd8e423e546be8d711ff2425c2da84f58a32001a279c4ad051d13c62e4898889db10c426a82e082a3054401344e9883a00c21f4c34d07d1139e45d84ad154503e607c829e87d712ac1b984df10620faa0e9c32d03a502d605a80268013190400440818412020484740878ade0bfc0434499865e41a47b040298a3200a2116c6d10db641a41164493866606b21f2c37307c912261a090a2805300a471f445188a21182242c4e31b5e37a2241c6491af512062da84678bc61b1c22c40298de6119a001c00300510456001811488eb000c7d3400980060022237c0030c49001e001800688cf000c360446180061b1222dc0031c6d116600186c288ab000c30f44518006188a227c5c90c2902e61a881a10b1e0cf412f8fa11d223f0458c80b900da3654288444d86922a02206c2f505e226ba204c5970c2e151c20943f18ade375a1f6c5811bd23b4479443e98b32107435543a3883a0f2c6f580c50b32195a0f8c2fd03e103e607c83a287c30d241958ee3055a35da028c62900a237721d1c06f02c10e6603682a4872b10741c0c59921f10d9e6f48daf0fb10d967af83639b621f621b0c2ad1fa90d7683e909286a7170430443198c8e1c4c58e8f6e83f31c840fc42d7867a097c0f28d9915e63e7a164c4d502f60df461842a9817e3d4214ac6470d9e1c4c7ce900109c509ee0f28f2a848b091401f42798112038a126c6d10fb1000e403800306ce0d947aa82478da208f2122c4371f95089e26d8065039108162a9807a8007201c3b18003044e08120d9c1b31e820c3c18680a9013e091a102c4a5040908ee3c880b109b202dc08b823a840b12bc3a984ab105e08147bc8824844f089c1b38365048a06cc6e28f411c320c3419380950b823d3c30887130d5a0674058827a848b000c25587fc848704946848f3102fe055c03e819080a7014c7a88123022e092a11ec41f09c508c62cc8fe8844f000c25787488123136c21884d7033e070c0e383d500ca0c6404841f98462186a001c1f90ec62034403880100061d241b383651cd612d459f409d86823bc2029c1551e9e3d440298315061a032c1ae90b102fd000e121822708760d9c1b28e6b049a03fc00187dd067e0d847be8b371d6e06ba001c36706c2138436886b5089a0d9473583091f06093407f843b000613c411e82f5013a1e4459b8eb31655) (ReplayFast.packedGroup 6 0x286a24cc009145615b426f448188c61b3c6be86e312e907f6517898700330d2c0a440098012006444d416b8d220c6441540098012006424c801b03fa29dc00c848109320cbc0b5847109fa04cc53884ad0c1637747c186290da216542cb8d810fee27b488b84758b6a11d488f44fd865e13f42dfc3570d2a1a9428144fd85e228fa240c009003600240b584990032097c0578341050e15dc0fe851f040a0bd451f8d99136907f61a3897682e70cb41a3817309c20a3c0fe8f4882d7002400c816b14ee299c197891306920d44067902902b605641fc848109fa140e25784e089fb0d2436886db0c9218c46b98b6506b205e44f68b1d0c51120612f80592076366451f416b803229dc00c8499065e244c240834909c23e0c2ed816a89330064533416b86921b4436d86490c6235cc5b2817902d512060b9897688c31af42df41eb83d6096200cc01909b6061c004444393de4074474424d8d8a093200cc0190886218c42d8471083a0cbc39b90fd21f2138c2a086d11b0218442408612888700640048443115a107427184850da21b6c43d8d810c62425c86e857705da1ee442784991de6225a221c019083a11c4271834f1bbe194c3678d7d20ae015c44c86d11b0213f436743fb8b3a4112182c48513e9006600c87d8841b0834151425d84be140a00cc30504ba0fec004841d003212144a640198da236041a080af00323682182c7d904ba0fec00486d11b0237a44a78341015e36842bb86130c1e0c1419a89690266260420e86d10d421b3c1e584430bd504c6098811f051b0324066802684bb0fec00485c70fb21b446c0825d1bd2425c23089f484bb1b3c6be8d71028a0d1c36d863100f606fc3688721033a0a342388f331f2a15041e580c10b2a1ab42dd85e30e0a1c2c15a8d81065e37a412e86728b8f1f6423886cf0da21c846c08a6f0c6e1fbc7998f950f7215042bb86130c1e0cd42da8a3d0bc604cc3638a690b8e165422c45bd9bd227fa230c5770f710fee32083fb0b7a1f6436786d10db61c843248d810c62118479185db0cb637a4460465ba03a3d7c3618b6512a60bd425883f1126d16f64a78b1111910fee3ec86cf0da21b6c6be86491b0218c40778d710cb61afa077c6d10c9203ba0b9c32d0da616f47b0864702e60fea320c0090dba1f642dfc6d10db616fc31885630a8a0bd432045bf8c9223247f185be8dbb1f6435ec25f0d9e1b4436d8d7d0c92360431886dd0ac635c403d865b12061af418a832f0c2243742e082ed05ea3bdc46d46dd84be29bc4888dcb061a418a369cd73065a16f40bc8f608d8b19244928dad20c60cf4528401f803e2492335c6d10c9219aa361cdad1ebe252a14ac33b05291b066d68a468d7f37a447446bd9b96246a35cc0e501ce00e405e46b3817e0fa2018c4ab00611ac6155909a804b0d3401246af895e3772355c34d0d3f166420f8dde8d371094356427f84fe16ca34bc4af10a91a0625788628cff176c7f3467d9bfa439a2ecc58d1f7d07ce2ec813503e519d647a8f5f13a117de25785f68cd7246c7af89f48cd337ac469446192ae3d7c469416b85ea0bc480e8d9302d63d244c4896b08c225020fec16b03f914be2b78050814b03ac05240558a5e0152166c2f105990b7620e8eee809f0b7402744a389461de22b1c3470ac5111e19d844688eb146423a465f865a1c1a287c3470a1d197619d91308c7b0d141a4834712c9002620f800888b70d141a48a3487030cb41474051865e01420a6cafb0d25025e20e8a66803f3d7c4ff4009803e11c41c0863d0012025c0a6834709c61b4436d8d810c6201ec51290f921fa150422d87cb142e18d684b8ff9090315e42be848088b743f487c854109c61b446c084710266116c3e98a31212e3fe42b885c70b6a11d488f445ba1fa43e42a0834709c61b3c6be81bd028a1b6c318807b0da236040ce8471065e425c7fc85790afa16d42f18705056a116c0e78688829b257c4b28349065e138c24286d10db625246c08631015e425c03d83570aee256417a8ff31271025e4448855069243e485a84e30d9e1b446be8d81037a015c27e40098012025c1a384e30d9e1b4436d8d7d0c9218c40de865b11e9025e4af896511860d2424283f909c625244ac86d10db618c431a4009911221541a388810e7e210427190b50d9e1b4436d8d7d0c9218c40de8d7321de2d940768057029a00bc04b80088b6f399c2da85599f3a3dbc04c80970af215f422843818b6e0e042ac4635867a08d45b245598b6e18d400f8559131e0b1c4ab8345065e138c6f382af0c81196e1968d7302d63d821bbc35f15150dd61bb837508a118d600f86350ab221741ca88628c6b007c31a43d587aa274477089a48caf067c4a64641865e1b4436d8d810c62425c308807b0aee17044b38ee112790b1e1a282c68c7b16dc50d463b94ce1b446c086379bd227aa2dbc01f09c61b3c6be85b68b7f23246d689688b6f37ac4ba40ef9a4a244200fc01f01de28742db85bf09c61b3c36d87210c623b8c0cf8a068b7f0d1427186cf0da21b6c39086311dc6073403d89c714b204bc0f28cf5125516de1c088b2858f0ab426240ef803e03bc097911b058e21f41ea90bf0d290f5603d8a12858f04bc1ca87d90a0a1b6c318854481df11c407782c707aa1f643688d810b6e37a447245b78fb21b446c086490d9e))))) (q (q (q (ReplayFast.packedGroup 6 0xdb481384570cba37942e085771172127478546f3855a0d14376c4af1bc91bae6ee8fe90c3605e481046e9963a425a370c33d09061b4418e467b8bae40fa020c4230166163c33d813880773634020803a8dbb039c06f842301791b4e21180b101c91b1e21180b11e851b160b5867120f2344a117c4d5045d1b0e211908a8c43188467585611cf63b14806409180ba024235dc5e70d751b06007800b02c9179e36085e709511b061d883bd077e300a0b8cc55189e05c45ea46bd981a35741d58c048d773004605469b9e6a3ef4070467981563eea09bc00b026d0716142828703de0c5c130810d038a070426380cb023208da33acf511a12092a0afc10d098212fc0e281c3062a032c125815f01f919ce04a8f428cd73784656465b85de1e8a320c015017a01847f5463781923d4a31ac2b1055a26a2310cd291d8e33aa201c67703ee100a10ec21d1ea1183e18d82b90511177e0ee89b88ae7097c3078572858b097c2ef40a5815e092c16281530149183e1a08489015e06bc0e881170519048e09181b08503097c6d0828120da037a301c0a100b202d403e81968bd70bbc3aa45df899e0d44067814f02a60c2402c81d08bbb01f401341d18112037a08cc1190252009a0e7c1cf03a21a222e5c33b067220fa2e3cf3d0e250a6e12d82ad05350f9634382f680e70f2c20d83e48087159403980428b7f0f2c20d88268317136c0c5402b82b200aa2dec19b1db2109c57a4535833a1a6c7cd448189022bcc29a43f386760fca240cff301a615dc176867081a707946cc860301a618e21c9c481072515662138af520c9047619f8fa3023a05fc0da4305825e0c122a2d0811dc514a67f482350e4912a66aa8d630772303224ccdc91c3a4302240c39108a11156875851d0a5111462ab8dfd054504560768114889b0bb486e44438c6243721c7c2af06b10e361c6838f08a10c7e02d8a77063e016c004844314e6129c231827d0da217742ef8d810692377415d805b00120cbc7fc9097051e14642b882f50fee26d422a856f0df601442e5841908761262221c05b0886118c36d86310a3628fa221c00900b60d2452a842b865e0bc42df43db89c218a4368864916390c7e02d8a6686270994013401d867e416400e831302fe092c0da84bf02a10c161a080af07b50b5e1638954859b0c7c20941d983b21f62159c0c52165097631e807a80b70b5c159805b0012097420e830484bb0b3412e8341015e2a040a4897d07b7404476581af097e04741258460859b09741bd82cc84bb0d0c88d856304be033c0578309053e097411f80de859b0b342538624859b298c2e982cd15450f564ab819f12c90b5e159805b00120b5c540866b08c50b5e16b8a81094e246c19684e10da20cf41ea906322350f5627086db0c621b441ab82f507b50b5e16b84a709c21b4432486c112350b5e22682d6863f0e3c1c6842b0ab10b5e53183f912650ace02d83d5094e13843688d8105ae0acc2218de9094e138436786bb0692377427e894d1dbe27bc213839513a2033c267814307960c7c735841115c9110e25384e10da2360427e8de909c21b6c31886d10c920d246ee8593088623a44a685d716ca35cc17680ff072a19d4010847b86360c4417244598c4211621eac2d700120d9c4f842d78566016c00482d7094e138436d86310da236041a4847b072a09a41978ff90c260a3c2e0857705ea1ee41ea447b894e138436d863109020bd423d4481894e1384368834907b736041978ff90c260a3c2e0857705da1d1477988da85af0e541ed834905ae120417a854485af11ec17a8a21136e0b5c48b448184aa26da23dc3490a890f6e34a86a50fb10ace02d800908f6129c27086db0c62146c15984e10da236046f489dc8567016c004847b094e138436d86310a361b446c083491bba164c13e85df0bba0acc057832f0c52184425485770af215f420c84810b6610ec3008ddb07b512a605784e10da236041a48ddd0b26002419786290c2215dc2bc857d050a120421d8eb3093216cc30083da893312e42d891228903172c37d84550ba61f8a159c269094e138436d86310a360d24352827d0bbe177419784530c520a3c2bc857d05ea120422a8679072a0aca240c1cf03a212a43ae447b883a43f427190f90a821b4436d8d810c62146c3f3863488c3070c7bb80de882f10741b74309819e0c0e82084ce81df3b8c47a405b8012016c0778a6b094e13843688d810606061c25f8ecb0c6d0c0e18184810b790c0e3dc85770c260c0c0a4897481df016c00480ef094e1384126c6cf0e42137c53740ef81de0d9c4fd40ef952a28ac1a685d321c61c046ee405b8012126402d89251242171c25384e10d9e1b446c091110d4e1c8406783511b7a164c1e5841d0c36185c209830908f61ab202dc05b049a03bc231424d86ca27ea02dc461019e0d440d0825f1b7a09342c9805b08c6129c36786d11bba1c8435386490606185c6d68d930bbe04042f58d810c921f6c2db8afb07960e3c209405b90320a541e5841d0fb21c8435384090826105c368861700b619246c085b702023e42230c4610c1e118c36786d11afa192486a86e3003d183e58889fa88c329ac23084628bd73e8419e85e39f8201b224cc0090932249449088f7094e00922e3c9251242232427ec34f02911266537849908c61b3c39084df9dc6) (q (ReplayFast.packedGroup 6 0xe0411a86d0822b015c08a8d928883284c43e80050882256c50d817311e91106257831f0c9e256c76f8a1b09c21b446c083470292289450f87cd13a209f46ee90971ff21504203c57b08e90f7e20f84e302eb111c368400582ea001450d41978d663d4208fc05d023e070480580e0831701240c5417582ea001451e4175800a065c0ba43c59cda16ca0cbc19714dd069620e83cb084e127c73484dc832f06940cb83df03a614041e243df8ce63b8c39486a507bb44a453443c59dc61c945348a67084e17f20d2c4d114d5065e0af891082eb00140ba8197108e3b7c01a88a5025e0f7418290c310e5065e18f8035122105d60028899063e05d41a686ae82eb15b454885d7095e108c26a833b09c21b3c36886d50d4e19246c084470d3a3e747c88613152a025407f85770802414c20f838b07920dc41e284130ac20a2a014c4e10da236046ee819b067618a43088b0b00510286253849f1171001600280a1142500160d28175014200140cb83df032e243c52c8a63014a10744f484a51e7d0f7e77185990e4e18b41ef80a5120e16fc48543df9dc61c9c31687251b0216641ef89e10b7e27921efcde9147d065e0298f51121e1acc48340a5813a3b2c244811709860292002c0a102ea066c0d2819707be0abc2038a5914c626cc1e580891e562c9c14a8f3d1b6e297c25b86650009101e1a283950b3229542528ddc87bf0cb41a2835922061a4420e87211dc629620cbc0a102aa3d440658345096a085c0cb82af164e26cc1ca89ac834b05d411d80a1034a240a1e3c6ed11b10696050817502f2108c0d282ad055e26641cdc0891e561bb48478f430ade0b56736827e834b0d140cbc41f220505e621180b31e8601020bac0a102f205d40508345032e0694487889714c6193c253832f13d20ab46f241a587c23b8c39486a505aa069432789dc834b118c4854197868a065c487889701220cbc52f850509e5065e0cb83e11dc61ca435281a50c160b56421864f10dd0696484864f13c5065e048890282eb02840ba8179863e225c1ca888e82eb02840bc8197065a0d1434f889714c6118c25386d10daa0a3c3248d810d3a06b46b98ff9212e025407f81750b8215dc8298371078d05e60508179032f065c44b856d14bd065e19683451dc616643758575112105e626a8431148e0d1477185991bba1c9424e83f2821702cc2c790e9027103f63248d810dd1028605080fd021605e40af88f51442140417e819709a614040cb8649065a06b46c0819b212e2874588829507b23cf44ea41978da244a450f4179863e21f2085c4d1001103f6050810b02f2134417e832d03a6108c339819709c21b4432481ad1ae6025407f8f4301ca03a406380cb0106009c16f810d208e03f41868c98832f288424f8a1e821702840858179806a23d2085c0a10216446c196817909c237e436d86490c6206b41ab835905da288431486e104ea27420bcc4af094a221207dccff024203ec726410b8de602840cd911b021613840cb84e301fe06940bc867b10da2224441816b088215d435684070c3506960cb80ff22360cb41ab81a5095a19ec50f410b8da219246b980ff0cf6287c085887c834b19ec32e8882832f35cc0a0c649048d034e0f28138814305040d281d3032e0cbc0af8345014224ac20e8de7055e09ec47140a1867a0bf424186930da2375415780a101a61f644e340a185fa02840e2c49d09c1065e0af833d05fa065c1cd849d014207142bb909704c71c4c39080ee832f0bf419e84830cd9028605080ab021a064c0cb807d0231074e059833d0b1e07120d2c1410a9a06940e9831f060a213a0e9c64f123506962a68141068a069c0d2831f1166074c157886b05f607942b7848101a60fdc18b8fd10c7202ac06b81c10bae37ba0e9c32d03a6115c1ef8de6834b15340a080b3067a163c2118ee71e2e19e42ec831b062e098c13081a50b3e15542ab849b0df60b54451856d14f91bee12580e32016072216ac5d7086a048416a8e4c8937089c032849b0beb10e4125454d82821bec182854d063e0e54424454d868a0d4e059832f067a3b9c2ec831b04c606942c9859f0c3637747f485550a9a1c9424e82ed1b020d4c7fc452981660cb419e8ee70bb20c6c13181a50b2614a430d41a58166108c2c783ff027239bc2b285ef0bea069401f46fb865a050419e8ee30b3214a2379c33d0b1e3b9c33c831704c2062a376c423215519ce17e87bd1d1a12dc6c580891cf9134625a867482831bb40a0815f9b1e3cc4054809f02bd0506376832f0ce6050426888f3140e066c3ec83cb052a1b4435686491b0235cc7fc84450a02282a268c4d1072a23b2268cee3072a15d42808a008283067c1f086950d4a05043ec892a8283067c34a86a50d261924156834509a2409c0a08501153519ce37683450df61a7c47984230de6138432c86d1055e19244d1867321dd1bce24e8675094a283a34fc3450d3d19d633a81290de51bee1978345055a1bd620f8de68de719d40aa808303211bb6376833f1efa0c7c37d831f07c20b1c45946ed868a0cbc37986ed11e620fc357c5990d5d1bb61a282ad07c21bb442746f3865e1bcc18f86f50df721d41ca887a8deb13441f088b28de70d1421186f30dea1a7c43d46f588461bcc4fa83450b321baa379c345055a067c284869301fe192487780950de6) (ReplayFast.packedGroup 6 0x3f4487b82e50a4a39f4153900b09350b4674086d0851343ac22a851d0a16124202ac4d505a20b6c02a8e7d15d611b209ac4d506fa04d405d904f08d907ce1f58026815b13541be813503e613ec056846d08660a22113c4b106c2056a0ecc5d706a2068426d84b101f60004068843f1ba102b61be8135207a414a00ec2bb0032120c06780ad00120d441138021053e164c2ce80b90aae0bec104855f0bb63e9422b82b9003a14dc0ec455f8ade12e4304455785760064113855e88af115c1814537863e44a4457884b162221da22bc31f0d9e1c8430b841d11650c0e18f84e30d9e1c8430b855710f5005681d90070a72005437242278576006406780ad00120d4418d831106060bec2b783fb01720b9411381c1003a3ddc1048256844f0aec00c830305f6033c1fd80b906360c44172856f03d6089a181c2bb0032033c1a883030382061c25f811d00c601bc07383698b520a8a181c0ad063e0aec00c848303b214dc176830309c21b4436d86490c6221c444c836908ad14e618f84e30da21924438853908ad14de05682bb0032099c241853706220c6c27d905b099d158618f8009057600641a885250c12127427086d10c9221c422b8475083a14e229bc2bb0032120c2ea85cf017214dc2c8806d0aca410a0ecc31f0012076442644eb89d6038a2afc3510611155e18f848511651556105856904ad14e644c82b1036e228a29bc31f0b82138c3688d811ff22262056c2bb00320d440678423015a15bc17d83fb03d6056c25c80b90c1207342f48385057214e401085a10a6d14e60f5803506220b94113cdef099d02e62ea85cf053201b401040ad806a0aec00c80cf01720d4429c80ad0bf2401c18d8311044e3a2426740ad815a022c82e90d1203502b621180ad01c915361d48d608a730aec00c80cf0846039a29bc61d038d0c0e24f84a711390ba61a88302844f00f4174415b819e0d44814815b02b2089c1f5c17b07d507ae04281ea8a4b07343e3831b05723e9415244ed86360c4427644fb86360c4482c44ed8a4a1f1a24dc41f0a2d120e1a881a104be3e8419e85e302f911d67c8884886270c4c81d420d8b3a0832231c31b1d71115e41e88671ebe219207cc31b01f110fe1e9822687d709943914361886236ea0e6c4fb0d1d00660f8805b039a006425285368033006416bc00510b1073644c801980b607c4002801905ae0d14253831f07d63b7c23186d10db6360431881cd06c2163c1c08ff90abe22fa1f5c2d7068a129c18f84630da21b6c324863106c2193c1f5838111990fae80e88c686c3195c16bc019094e11d20ecc43f063e2c4443c410b81ce039403e817a816b34240928f31013e02a40bf80b500fa063a069c0830bb9016e0f8800501a6042c1f5836103b2016c17e82d7119e0b1c4aa833d04f6120c24d894285af3e3c16b405b80b621821b0c00503e2034c08583eb1316208c21f816705fa0d84493845714060cf413d84831386126e349910888af0cb41a2819f02d61a4c32e8d7d0c92115c6b84361887e3e3c1b08a02887f0c7c45843eb9306076454342f79f1e3cc44fd80950b020faa085c0d303e2001421f810b05ee0024121849b04f61404261c34509e6130c1968359055e0e544a344c3872a234a24dc0090486140427984c2887f042c0ec8009130e090c28088c906ef260410fc19b083a0f2c771836f0e4a3604345843f1ccd042e1bb853900121404276810b04f6126c10f853d86be24aa29cc009131e0ddc17e84ed11960f84771895109a61c92276c24300110dde1bb897e893714f44e0448f86763d2c7a484e11b6204521c0c38105da123a069c1f101a603161a580c506a7107c329421f9bd60cec30a410b865e0d7c6f58fd50caa35f415686491b021b3c4798685141503ae1af8a9081a707c400280eb1306034c1a2832f0de903ae00281f10216175c258869901f603ac33d80ff09aa04cc276849b06a614e41b6868081d70cf42c78ee7016603ac2118f17043e03a229cc19f07aa2304223872486a70d1427086cf0da21b6c39086490c6235cc1ea835311a5126e09984ed10b62324257849a8a5312ac257885e8a4f12ac4a9410b800a07c44ba8035084613cc08584c289e71a4439084f31dc6264a279c6910e423b8c3488d7d0cba19a2261c19f07aa23042ba8952895b108c08543d59dc60f52069c2af055a250c06989548937108c24d833d1dce02cc13080e51dd603a224dc94f08460cec270841f0da219246c08613163a324223ac025130d11067d78d7085ef03142934235863e22a20f8ca1303df110400282f7143618f423a82351f1e07bc17e88f50dc228820f7c4b503de289450f85291f0210c424d8a1c83df3e3c47d812d1d1a1ef427681f103de0e0a11acf8f11ea12ac11a449b9f360a52247c33d0a72138217bc441090211d42208a1b0936287c1a3819d05ee275c4ed8033893e00ca17bc44102ce28840a5c347065e067424f91291c2a18947a486cf0da20ac40a58d8105ee3fe484b86870b8609b4247449b943e27442388167144a015e2558056851715bc1454057868e0cbc27090ad1e9218a413e8ddd0da2015c2bf8d81000e170c7fc4489881e1ab2240ce8d096e1ef473e83f1164e02247298f5c88eb00144ad4033884e42b40198ddc87d710841f54243896a090a22bc115037d08d619e834709c2))) (q (ReplayFast.packedGroup 6 0xaec014805b000a07bc00a894f014212044a940a1a2521b3c36d87210c620f5204fc2bb0052016c25282bb00520acc0f740818da219247af8a66809f19246be819d037e073c08a4029802a00a414884b70bae0bf4096804f0b5602040c9850101f60592014c04f002a00a419f8125013e0bf43c88243129a02a4270849d21f6064c04480a081531b446c08de912ed027e00a8029024a0cfc7988791013e02a417e8243015a0d1c078808900fa0b7c82840f18332063c24e90da815b02b400a8a8705ee2a32056c63b07b900a602780ad01e2254c460894f12ae0d242ba861b1e46150429388c10aea186c19d84e10c521b442b886491b02364c0d68119088a170c7aa83d9005103c605688e9015a27bc15d801502ce02b44f584ab000503b619d86491b0211246c94003868e0cec0ce84e1215a3d2436886491b022c2c6c981ad022a18443098111011a146422280030d161bbc1e683cb0b0502b6027815d015a03b419c88c911a618a422983490b020ac44658121117d03b60ae80ed09c20cdc02786d10db619246c08631222a184c13a813481db00545888337015a0574027897f08460bf431484e10aee1b443248d81222a43fc08c809501fe17041ff8eaf05cd02b60ae82bb002a059c0ce84e10d9e1b446be8d81015a0ce488b861301da0d1c70a86251ae20ac413686890b7203c415a83e481db138436787211afa24941a78f8320ae00dc37885db028624846fe9014815b057427086d11b0219243678d7d033a0aec19b911521fe184c58e826f1c2a29bc1a78f831bba415c07680ac82bb057402784ab12f107ce20f912282bb0574255891483b30d9c48e415d893a12ac534834702d635f43908d7114fa3e54378847914f237f40ae41959f2a415c37885db0cf904d62b18358825312ac46641199cce445c46040b988861b6a00ecdb3003a38d2050c6c1208e0c5415b80a080d301a482540a18d820594823819500de199a027c01503420d44267815303920bf409480a103320464132804f1e55028600a84cf05fa07242aa81831fe202e40504129802a072417e84cf02a6053c1a880cf026a06640948312826b00540e482fd099e0d44067818320820c4409a41c9899e054c0a780cf06a2020c0448312826b410423180de81a33fc414f8399047e173c17340a19fda0bf41a8814f0306034423d81c70732131c882401f803e2a2a049cd1117e608ac69f40758d7e244a00ac0bd01260cf415d801904be00547738009026a3b7c3dc857710b201d444c851f065e184c389871d1afa1c843528d7109c236247ca80a0826b02f404982bb0032097c19e8ee70012005442c889900ea028c44f884511460a548358380817b024c15d8019063e0cf412f8ee6812702f418f8135094a02f418f8092826b0024458836710f1024e27086d11b02024a05ec0bd026a0724252889e839302f40e48edf09aa08f436884471089028605084e6839304d405e854a826b0aec00a81f3017a076476f843b0392083409a41d9857600540f980bd03b2083445c88ad1176052c43d420d913e00de0ce84e10d9e35f41a78ddd1f06415401b905683e702f400a81d9114613843688d8100ea06742388899065e425c7fc8b0b02ad0766429886310b60ce4229862906920ac42bb8ddd10a2164c21186d68393172c429886310b620ec1ed8452826b22b43ac884f068e123a05ec4af017a067409a8173068e0cbc27081490da2360458590971ff2055c01a891a82af146413e8ddd0a8216d42b88466826b29bc05e84e10da236043678d7d033a0d3c27e8ddd1f06415c2a08145026a3b7c4f587ef14d20ce488b84070c5104d615d8d810c9227ac48880ad1f3a09bc7b740bd817a00544be40bd802a253400a80bd08a60ac41a4893d0243108c29740bd802a25d2056c5411b02399c2da8d8106763dbc7338b0b0d1214642b8845881470c7c44d4093913637a44384075868e226202ac26501920f4c0518092803b157424b401585760064241807505f6007402a82bb00320d440678edf002a14e420c82651dbe033c35c4075857600640678055003a3b7c00482bb0032175c1a8807505d602b40e484c7097e02f41f88465039a0e0a05ec31f0bae127427090d90da203fc3248871218611d2056c2bb003201d41fd856f003a175c17580551dbe00241a88e7101f20a9c05e829f054a01bc2c9859b02c204841738ff1047e00fc071906f0832176c181407580aa007476f82bb0032175c1a8801506360c4427682e501fe158202ac2bb0032007426a85d706a2068403a82fb019e089c09a805519fe072418984c709960834302846902ae0b4c16c82990be641ba02ac1a106a2175c17d80cf044e04d421180551dbe410473890c71eee1b7203ac2bb003200742eb80ad05d607640678393057233fc0f9807f041201d215cc0cf0ade175c1a88e7101f20a9c14f806f02c2048476f82eb05ce08fc36e42a78bae0c441728f770d96095a056c2bb0032007426a85d706a2033c1138423054e072426380ad02ae433c7e88393054a401c03682b920de107c1b043eb86921baa1b0c5db0bde19846ae89bd094a43f44e640ad8576006400e80cf06a2175c05682a719fe0c4c10681c9098e108c1b0858b00be183c8444361899218748878ff6854f0aec00c801d06a2175c0678227084603e4820831109da) (q (ReplayFast.packedGroup 6 0x2043d989f70fb210741e582950da2194c3228ddf0d5a35f43248d810186150482b80f30b6d020604b808109c5007e00f8363151505d6071807503b223aa0b2c0e300e601d4464815d929e0d944bf4129825213541af841f006e138c0ba8a2a8253031451740e380ea04a4071815d02ca27fc1a784d5096e107c27186531bbe1b4420783f3084a3d520b2c423083e059201bc4a5006d059627186d10c9207120aec0e300ea24941a7802900ea2414211841f02ca06646ef40e380e601d44648073129e00a44b48423083e138c36886491b024454291809501c504fe29e88f880eb04fc0e5807502ba04440148365147d01d609f81cb00ea138c20c8182839701cc014818f03c2072c4a8895703f308b43ec41cb883e138c36886db0c6219248778d7303363d7c086898e8347031448041998b26066209fc1a3084604fa0d1c1a30846060e0148903047a00a436786db0c62060c47441a38846063c09fc141027d05762a3823c81c731c407180891cf504a6094815d14d106660cc827882bb12ac094815d0052138436886491b02068c525891f13f20ccc24981cb012a108c13c89bb0d8607743098b1d19dd068e09481f9005213843688649034608bc48e41f9825213843688649005207e483289df222a0254014842304f21b0c09489df02ba107c57441f989c21b446c080291e3e24120d1c1cb041904a609481a30406044412189ef068e07e48324243a10a282a115c35f03e1080e0d1822b040507e632386491afa1b440fc422b844e0d1c0b585471afa07e60fc84e2844f421453e4203834600a452084ab065a0d1c1ed865883071c841a3836b11b6022407181831235068e48a81a3095613820d1c2270215060e0d1861a825304a40c180730406254c588898884074214039802903c3252c588896a830704a403988cb005207843ec412982ba060c0eb8073025242144bc412980e604a20ebc073005212ac4b64183884601cc0c1820303ad060e03980291296231419584e10da219246c09115012a038c30980891cf62c7485b415d805212740ae81830486138436886490455090e0c1815d123a127427086d1045f3604888422b839627e4106d06513bd072e7af90ff150a044c524418382ba060c0e58347093a0ca41478e1509c21b4432486a5033a08348328d93035a0af44f7826b0615083624e84e100eb1b446c080748397127427086d11b020d1c0b381cb0cb2000c19683da839700a44838de911cd060e0ae8073030608340ae8073093a00a446581e1084213920c1c029129625ac58888c482bb127401481830846138436886491b02072c0ae8f1f123d072e48289df038b1e6c88a4183893a072c2118183038a089e3688d81042f3c7c48a420d893a080e27086d10c9241944bc41d78052078427041cb893a108c0c1849d039600a4473832f1c2a0ac41e341cb893a01cc01488c50846060a0dbcd7d0e4208ca0d1c59303333cac2b7827e832f42144c9418f80e6231a0c1c4e10da2192409f416591d6108c361912111b905763cd8492827f1e6c8774125827e068c72b411180522772086c331069206dc3848b0280e701cc086811114ce0d944f54111821a04440398125000a446c840815d16223b8c4e8415d83360cd450e89ed04b60ab40b586890a120b04813412593ea2c4453b40738222043403981b31236098c03a41238966048a08ac01b14c50446086807306a2061c06781110392131c25f84b701ce037c32085a90c6d04360148073009a001411d84b7021a048c08a8a81069a27c448b8ee303361c94390835c822b01cc25b8123021a00a40268a20821b01cc25b8423094a107c663404d89aa061c26780cf0392015408a84c902a6053c086818302f60df402681d10805048e218821c824312940124115830e133c02a84c702a6053c117407380e604544f781110476287c53e848d14e104560398111000a014c08a8121141e122c4eb41218222001411d849f13a2122c2748a06822b01cc088800500a60454090848b1501048608880531441045608880050476127c08a90c3091629da08ac1110476127c8618a1c8223061c26780cf097e13240a9814f02fe075c0918026821700a448140f1868a0d24480407380e603c45348a7d13de0f8450f40f180e600a40e480cf122a290407380df083202542718db1092501ce03980f1210a0012078c073021604444888f4f06863d44065815500e6001425a8217164e048447280f102290486039800511ea0ab408ac5c9204d044649088fd12660f84477410b80e6001404dc66f225101ce03984cf029e054c22580cf0392028404d8111021604541b19064822b00a41b289e4822329cc085d1290da2192487880de80e7133c0a781530896033c0e480a100e6245a04dc10b14de026c014811114ce04544fd819713a5045628a819b1db2191c32887210c32186c2ed8701097a10940e5409b805204440cd844b150e27ec04d8ed9083a0f2c323864d0c921ab435186d10d9210f426e4111800a112c526410b805228f453385bd13d501ce24f80e701be106404a84dd0da21a84039891281f7127c10140f1855a0abc46a40d185522482056c47b01a102a625784a5115102860bd8270813f015408580cd02f63c940134029857600a402d84a5057600a40f780a1013e001427086db0c62067c4ba40a1813e) (ReplayFast.packedGroup 6 0x37c05f84190ae63e3c05290b5010e25ac4b983e903e1021e4ad803113120fa44c9405b86520abc7904007803e021c003801f015602e402d80cd124a23dc1d1891c819b068c09f83a30fb207c446b86db05de110a02dc8c31192234c45f88cb1dc6105c15780f1065e1cac252863100b60d54066815c8173007c055800701920cd405c80ef124a23dc20f836f07d2129406840ef800e007c0648335015604b405c841d008e236c00f80c905de03c448a812301de1ca439586a50c6213741aa84a5055e23f2096c01f019224044718047055e0bbc497871502461a5449986a5063902e647c892b123a237c77182af05de0de2055c58f0272049c25680b308463a3c6ec870d025a12dc8804007803e001c043c08904f62c9c04382ff03d215bc0bc8dfd00eb0e0c29f40079222007c1628197000e01d4210891b006206941a782bb216a377c05f85931b7a0c3448a81ab096e007c0cb825f0c4602e42bb8da120e60a0c74b80ab03f62abc27b818902360a241468dfd06d212620d5c4b7003e065c12f8623017215dc6d0907305063a5c0558aaf0c1207ec08d8603039902e61e590970e261c6c38e86a70d461a941f18f2909ba0e7c04a8415017e0a0203ac91d11be232c20f82ef0172138a003c01f032e244c481801f032e246c0b38501034a06741a78915095610841e581bf0ca619146ef8e6b00ea3d242be80c30852001a02bc421095606ac1b980570da240c422281fe837f10840d583730dfd069600f82c5118d065e2c78139024e02cc748415d803e0324462822b121d052e0048234825312742f3412780821b0a08bc347033d04460f88a1881db09a400f40bd82ce02f200cc2bb0031016e15d805a81d70aec0f740d582ce0c7a028c34900a103261628004813707546384081866e19246c0911504ee184a009cf43002642aa039c3330226009a019c033217209d460e40339a06198c69d402982ea0fbc0a180ff1c61009e16884e0803f007c4f58367003e009c533401f8052035404d84b5003e0204019802701920cbc21084e30d9e1b6c6be86311ae23d840a182ef02ea00c44ce402981aa026c19784b501020d1c0198027003e00a4064807313c5026e01989f1003e00cc0408111065e0d1c04d8127096e1294075409b813627ba06ac033004e27b2040c03301010336177893c80e712ac1b9866b01d500ce1b3803280af10841b984ab00ae1b4426e40578d421ad425d40338066009c00f80c9004e00cc039897700ae011c53840578052294c52c847102ce015a064c1271e76381c0228520806700cc01380d5019201cc00f8563024e009c25b80cd1bd21604389851f1afa0bb422040eb9e920a3c0a18e74819b00dc53b40c9803e009c03980cc8067009c064803301ab0d9c539403386ce00ca03ac19d034900ce0b38075006629c203ac0751535032603980270052032406a87d9131503568948978819b049c703809507da25da064c6d11b0237a47fc84f112d502de35281b709c501d604d814a80670d1c0ce803280c30d241474047883e00c2013c01f00e600a47bc8791022e009c023894f13be27e478f87130e3a35f43528deb09c6274c20c809e808f007c7bc802700e63df418883270f22045c07f80b7016200a421186c7008e1b0c05f828d00c201d406480eb145103262e48f1f0e261c646be8683037e0c1c12781dd059d01d649f86b112b901864b481f106be2942013c01f1efa0c443c88117016e02c47bc84d900e601841a38027017e0a34329841901d201f478a80d4804f1c8c013807d01bd0186039894d00e6007c7bc8f7d06220c9c3c88117016e02c401484230d8e011c05f828d215e18f403080750e3e18c41aa829b03e20bbc49c40758536258478f81f080c325cc4c985eb128d011e39185dd01c1007e0398047032e01840ae8075017e007c1a780970ca501860238197038a03b40948075008e065c0e280ed09aa108c05f80c9019a0184537834f20aa3d2c32a849d0c923e7404a8ce706fa009c21a83f281db07140148047032e01d405f862b0396066c014834f20aa3d2c32a8d7d0c9236047ce80ed20ca27e483e902f0c2503b60768a4a83972a448428a50838b011c0398197005225a44a783330846107c27186d10c92360488a86130a4602542bb8322833f0d3c1a58a2e833307c48328a28832f011c4928073008e232403a80bf069e0d4a0bac0892141011e03a8047023302fc20f90b4808f011c040807301fa12144bb40fd883a25da023c047010201cc0c7819f12b5011e0ba8075008e0206039894c808f0334064804700e603f434a86a509c21274349864921de02546b980ff09c6108c014808109aa339c33b837d1e56009c38b843505de18fc3d140818c9235cc6c0832d0336065c83483490102046207ec36b00e6108c1968029210a25e425b813501fa1b44271871701122c9c2b78f2b1bfa19dc295404780e60cb40148973008e063e34a86a50479011e1a4807300520d64158893b069203342118029164e15bc795829d0b660144853849d03ae003c02382c883071294861417580ea063c05f88e9068e06fc6be86910052240c41582b10caa360448d8217096e236c2b781f282cb1adc2d9410d8c8e19240db910681c7066c27186d10db619243188d73021a43ba040c2c10d8901d60b2807501c6007c1a78175033a)))) (q (q (ReplayFast.packedGroup 6 0x2442118036804b0004451401980c20064000885503e2257431e82f10d2e189200cc6ab00c2000400c897310c6261c340802480c303140f880d101c202e406280d101c207c403088f704ba1a4405b869480c3000c06280d101d603840588061084610c40f88335096212bc31484e10aee03343674061818a03441a780e1029207c419a8a2b05e20182075c0e10bf607c2070c00110f90186257806081a303140f880011112045c2158a2e819b3c5c7cd40b9821a36b2059c64f01a9028e0f8887f03be28a204ec147018606ea04bc4af0c4902361c58cec80bb0ccc15d81db0c96449c02e40819c2e3b240d8407b8cca0a2202ec2cb0425015e1e584270b021a34227402585e20d143124007800e009402b80bd094e000c21184e10d9e35f402e89690dc6294202ec4a709c21b3c6be80bd065e442c4b9805100c215bc17a893a80af000c0128005000e129c27086d10c92033c2118507004a000c0028031003e042a012c335000e128c15d84a70006108c23884e10da21b6c6c086310c2615dc02b80b1004a01ec04082a1011a27fc20f805c811b159c4be4081894e138436d863104ba07f203dc471000e129c25184e10db618c402b802509fa146c4ba405d83aa0c8a012c003084600040188037004a146c03d83451471015e00384771236001c25384e10db618c423b80478a36244201cc2f100c100960018423000200c401b8a91004a28a201bcf7d061a1e44058811e800f000400380151115001e0038001114600dc0008858803f033c1a8842302fa097c05981390b3a13ac14f40078006108c00f80070063033c369401f80020054001842308e2007c067818701ce039425f84c9007202540598871108a429437c808115de1a4c139889906b640ac282401f8002011c18e400986da016a003c0031efa0c343c880ff0c9e02c4238800101f6001c0e08f7701c1001e05f805d10ee229c441829b1171000e001800101aa228a001c00101aa226400080a30006000400480d5113d000e001841d069e0674271864507961b3c3568d7d08fa35c2001c0030002035442c40038006001c0c384bf1d9600c2003c00101aa226c00f80030ba6015a001c00101aa000c42d800101aa20ec42e800110c6000400a81f910ad000e000801501aa001c001888d1086223c0468b1110dd023600a817d0b26225c20e90f880070354000800310e22114588889a8007000406a817d0b260cd400188a50e96052c423841d0fb20f2c14a86d11eaa1a9c3248d81085a0b32001c0d50006023420e86d91165023600480d509c643e436786d1116622ec3ac86a70c9236041e582dd035a364c3098e670826023401781030af215f42e2838c8007213c00190f8800f000406a82d70002035402384e30006001c3ec88b3114a116c2a240478d9e1c8404b8ee3115a011c42740978db618c4368833510fe21042a8888880af000406a82d70012015c44288b5091622ea02bc00101aa0b5c01880010012035404e80af1d9603fc25f8461017e015c07d88ae80af03ec45c83e9110500c600080d51136007e00080d5001221c40c1889e800f10744404003883a2122000c01f00620324018801f00ae097c0018001000e025c27186d120c60c3419e8b290395015e00f8031019202e2018c03100ae0332018c01f000206e406680b30b1e108c0188dd9164e09e41e98f70819b000c0008007012e138c36786d11afa192405c8deb033102e60038003012e138c3688d810c92007c25b833b1cce184c7c88f9d0b8215dc07f80950aa5000e000841f000e138c36d86311bee0bb436886491ae603fc3678d7d1ae2050c0768167032612741a380d10005015e256801e80631354059858f0082376426682e08003007c00082c5019202e44bf841d0796001c0cd80cd130200c40df80571fc225a2066c01f0002032416280b912fe001c28089690fb21b443248d8119ea084c733866501fe170455740c98b1e02cc2118197164e15bc1e2827881730004003801f058a03f427186d10c9236046b980b920c6399c19e80c912d625b422285fc819342140688349132502e600386491ae603fc6c0801f096e33d473386651f69011e1a280d08003007c000833d008e3b9c18d82bf0959011e00f82bb019209ec07580070a02011c4bf8377130d011e0d3832d0c7a130c279838f1281000600f8179000e007c05c800112ba25fc4c38ee3082e16641f4841d0796087c3928727093a02fc4c086a11b0218b47b78e67082603c42bb85c107120e7c364809501be0a14044866509dd00060008083008e12d40904047812e093426e84a514d50006000801f000e069c066804681df14545374047812e093426e80ef2226011c26f40ef894a2a1a023c3cb0e4e18b439286a1008e129405f870101be104c04a839f0d91033625a821d1e9e3d4426d8123019a13042668439061a0c5c065812500b2426205cc007025a03bc0f880b912e504b688d8007003e0324068823c824308742fa8f5081e325744c38121130503be07e863d09c6034619986d11f6e1b6a066c155032102e61ca896a809f013c3494087881e030c06086ad08de11f42dd842e808f105422f82dc800f007c003813d015e15cc07480df083202fc0438047033e194a023c087003e001c6e28f8f014a25a40238980810f007c00383411efa3714057813d01d2) (q (ReplayFast.packedGroup 6 0x17b42ff818118c900260008073009a002478f871d0c5e06a404a8051084603a40e48039144501460008a74801300044e48a990012108c0288a3680f7108c1cd405d80022a0c0148013004201cc026908500022a844c88a9900820184504404d81123cac593856f006336dc757853e80530004009803100524184541802100e600041a4802500923cbc3aa8019055e0b145114049800229ea014c00111a200a45328935154e15645524029800223440248029210a29ea014c001126200a449640498002234419787e9121a29844b88a5d0796109c79e868b0c8e1c4c39286550d523e447ce90011e463ecc2048105018616da018c3d701123cac593856f1d6636dc29f40298796171c78f4013805212dc009803100022a0c010800100720124055804d144501260008049146500c60008029002600c453289cf153e02ac093804f142100c600090a9005200c4009805d011a01ec4bd408d8002272c54e82ef0156049c689867104ee283203dc00100c229d4055801880bb00045308a5712e202ac03089e680630004009890d126224d449488e102f2049c00488f100ba23fa009c001096e0fbc0ba80ff028601ec01890a91c62004a018c4b707de04ac08d8175011200c40a9824b0141004e0008013131901ee00089290027108c0094029800212dc039802907ae00c40108049150600e4003404986a2033c0c381c9058a0c2406f84c7097e0994320403980120092018c4b700f500a600090a912f6000425b843b02ce00a4830804900020f2c196819b087637dc2878d130cbe1a4434980990b821ab43248d8101e63e442918039058200c42398aa680f702240ba8f2b0ade3b0c03d4087817e3eca009c3ef002605d2039c001123101861a4819b02d635f4390905720aa3e54799847d0911017e04480dd20e901761c982b103ba0232028c4cf029e027a027c2b1213501261a3832d1bee143c0278690808f0fd475b40338d7604a401984a9076a355a019c3c121e5009e00089fd213e293a012c001137100860008a44803f00045414019800227ca00ac00112f5001e0008a22800700040014005800229b2001c5df13e5000600180010029000e00280270036006402380330ada0cec0028003004e007c0678423000e009452689e514b60d241f5816b0b261c840108f230636099c2ed906f007e15941fd85b3081a183201fc05f007e15ac2d94033800a009c0038001004a00ca023c005004e001c0128114804f001c00c80030002009402380490ada009c0b9896d09aa111c3688502804f00640128001004e01242b6833b033625a40868d93020e040425780391f15012600c8003004a0004013842310ae22340868f9d012a0464072404792de224c0b98a4c8067006c449402794a2225c0b98972803300644818025804a009c01980470006127426a804908620fcc12340498666000420f84e30da21b6c8348631160602a2023c027004a00cc257800309aa001c00083df117500ce0028027210a00040128047009236b4028810d0065014611380268093000c0139085000222e42568877083e038c4534047800e000425788b48067006c2944027804a12bc01283350006000424e8019000a213c003884d004e184478f85c1109613542188d83224a101420f804909c6056c367883b1afa1c84378867f1f29009e00c8001109e1c4c38e86a509c606dc0194025800a009c01284e10da219246d6800110b2001c00d889e804b00040128050804f0144013805d0032011c270405d804e000400c8844804f06741998073004e1384087810300721b3a023c6db0c62011a028c0030002006448d833300e6009c27081090da222e400384d5088e22ea01cc7211afa0d3c82a90571e663e540e780868067000400c80051076001c00d884c804b006419a84e10db618c44888019004a2c0a018c4b7194631cc17f805c804b0bc44224019803212bc01c801901aa02c401284d9017a00140198163000e108c01880610692138436786d11b0218a40288ff90aee055c2008f170ede1f9c1e486010a69018600c80bd004a00e44b983470072006405e81670a0a189201cc019004a02f451e4025803203540028031004a0064178806100720064012832905e2059c3408563051d00e600c802505e20ca40c78f60806702cc00c4025803212bc002801901aa0a8419a8a6f017a138431486cf0aee35f439080250162001c21180310b12376478b8677099a00e44c1894f096200ca01cc00520ae1bc47ca8a6b028637f481a4025866a29bc314857709c21b3c002801901aa0a840ef80bd13f202c421180310b12260433b81b70135006600280010032000c018885880330064197819d004a0d24003841f0c8a43e485a84e3081e030c36786d10d5a35f46c085bb20ae184c27a86108033000444c4005817200640028039016e0bc4030c349012d00e601c80b900c200640028a2f1202446c1fc4039817203540b38019084600dc04880b902ce01842fb80388123001c05c80d500c2006451d8091014d00e605c816700c2006400280a3065200e205cc06101c102de0308a1a814f018400c800503be28e2030c6ab00c100de048803680c30064002802500c2246c0a08dac80c3009406a81670032018400c8005004a077c06a816715220d141028f7d0f22029c2bb8007061a16240c58aa280c3) (ReplayFast.packedGroup 6 0x3e741ac802f088a1a2c1e683cf0796160c025808e80d70d5c348872100d61c0c06a8ee3021d01ae035810480c339cc0408061003d020617e8e7300e6134c0e980c90e4a025a030c073023e018400c801500360f840034061803205ac6be872106be001c0308119096a065202dc2fd1f1e02d40af8f311ce6025400a80490032046402884270b02106c2a4405781120022029c2af00090006029803500a608ec023864f000203e2029c0a50002033400d80810366057c0298b3100ae028464b80a301a2031407981150206109c02d86310979028e2c08050814307dc0468c6880af02e405080a30166015c05e40cd819a02940b480018036000404040cd81c2006c052816d0102000407c409397ea35041d78d44811b023400d80ef0002024c07985eb0189024e00d81dd0222049409e408d811a029c0ee80e281030334058801b01360aac0b480b1019a026c15580eb004e31a476380811d9e39ec76284d70126172408540a5814a038401283050036174c0b680ef000a001c157875700421724024414182820e1c0a441538b4e39846588cd5074232fa0a7cc9319220e94647413d865e173209acfdf026904de75b820101d104b658a88388257000404d80cd055602c208ec113164d03e61808c8a8117022c00240f789fe097c0ad403184ae00c412c40719b6e01c2069c3850039033e4a2839101cd030e32a8d7d09a61a44226406b9dc6041a02fc0071dc6007a02cc05d1b79013e18b907500b9007600e8cbd19a20e7c657401d803a0eac1db8ca8803b01ac65d400980be0614027813d000a0bf40048627009e01f402c818d030a04f400282fd0012007404180250dbe3b4c1cb8f4d09ee034c0fd81e31cca0a141de83b1018605e437b40c39a3a34b410d8cfc80bf063403e8185009e04f400282fd0012007404180250312017c06186df093213dc0fd8c748187013c09e800505fa00240c285f32029013e00282fd0042009417e8e7b009e006205dceb7025500de7bc8036815b08643104017802e04da045c15d01c100060008115055e02ca038ceaf028101a62f2843680cf0b6c07b400f801e005c045406397ca00b601682e6808f05b406180fc8037133c00d80cf00c63b0c0e480df01ce02b4033816300d2011c2b7853e80d3033c03180ad06a23e040e34063815a120c00d80cf099e39c405d806306a2033c267801b015a03e403381c7099612fc0d08035067e3e8c76f811d064a3ddc111807100d2039c2d3853e80c71b747bb8062815b04b405680e0825b006c26780cf0392053c0a98157002502b6002816702e6007c067801b02ce04b400c86d302ba0cbc08f8351099e00840288119094616046f480491e1e1c4c158872102c20092033c351019e133c00d8067015a05c40ba86d3025a0384002811f0032007c01080510232128c6f480490e261c840b0c61b0b263f1c1528161062238420bac171015a05ce03980e1000a047c1fc802082e30bec03340ad80ce006c26780cf029e054c17c81d102fe004a033c17106a2033c0e384bf0036133c1808173006a3e8c76f811d1eee01c403480e70b4e0b0c25c828880c7033c1a8806305f60fec7f880670b9e02b2031c4cf00c607240454173819e05c405d8e7109063a2436e4171819e0d447a781c9099e037c0a7815302fe004c17e816282db05b417a82f301d505b605882f1017103b61a480ec822737f40a4409782263b8c04b40438ade010a0b4c305006a00140288019023e1312055c32f06720332054c0ab01d60cb405440ab86520ccc0554003800600820b1c15f058a072406782e901ce037c18d831104ca108c82f415b80ba0a7a0a8c0cb09b6070c0ac817f02a2037c04280648197136c0658ffe82af05fc06f41298c6604a4171414b88a20e5a0a4c14902ae052c0ad8c06807b07d470b803d01d10576178802081df446c07740ed865608e2015c4db0056070a061c0ed05de030a0adc157074e303a0abc14902960ef41d28c0882970f041df854c82931af46ae83c3075a357a0a3cca1186e102c64f41418282145c29d881a828705c40a1816902ee31820a1cbe302da2f5a0a0c51702820ed41ce8c088283300c1d48d5081a701f404180dd01b61444069413f8e261c746be862f1f663d14877412d830e12fc765412b86fe153a094c1ed0489017e06e8439010601f479b8237061e017c1434001800218d2093c0011f99049600090608243000484a411f800241ea08dc0011ff904660008a7e822f0004401411580022762089c00112c5043e0008886821b000445b410b80022a3a083c001146d04160008aa48207000450641018002261207ec001115503ee0008a8881e700044f340f18002295a076c001112903ae0008a4e81c7000453240e18002228206ac001117903460008a04819b00044fe40c580022822061c00110d102f600089ca817300044d840b7800226a2059c001134102c600089be8157000449140a980022432053c001139d028e00089c8814300044e2409f800228ca04dc001145902660008a96812f00044ca409180022a7a046c001142101ee17d83f680db1634848406780da0a64152405d861a39fa026c0671b7100e618b8261048100a636f8c9e80270014004c029002601740008021001224d45538a9f154a05e408985c9142201ec4e781270cb60ac40ee8cf318b6))) (q (q (ReplayFast.packedGroup 6 0x34bc6e18bf08037000400a4017836e007a009c11b1916003e648800f192a18141de8c92801f159424c8038801b007c00c80ed00a1002608984b700e1000e0368001801e000c00484b70001000e004843b0002000c15d800b0bae17c400680130432005c6668cc90a261b9a00bc0130012000430280030bae002c00d8017003e00746da812d197a11741d48062803b000c7ee801c802f000430280030012175c005801b07820e9c00b801300063f7401340179b6a04b45f0845d0059004e00086050016006c08d8025191632846528225074e31ec6da8c9e80130004001800f001201cc097815f0971003e300800080130024002800309a2002c0dc80cf025a018409b4009803603bc00f800901fa043c017810c8013012400d8f93002e191a000c01b00be0024007800100e60cec00d80ef05da1cac3188012801f0bec00140098006002c00d8009001e07ac0148db5029201fc8018dc709ee0fc40694029801e0024001825103ca009e00f801d800a006c00383e10031004e1ab8004801f003c00080730676006c002801f0462001a007c0090016006c08d800f0d363c0484e8db51f7a05042d9400f80060024005811b0cea004c0128229074a0ef40678cbc8013006c001856f1daa002408d86750232003c25080138c3e0092007c003023615942f785a50092002c28082910ba20f4401f4009801e0024651400f80163282004c3a5077e00a45ee4003800615bc005800f0012039c074825705aa0962004c00f0012032c001856f00160224042808b194a32841de83b3074e328c64e8c9f09623c4c742400f8012032c26d80030016003c0e18151005603940ac8073003205ec5888050801f000c004800f010a136c063824b00ca10e424a400f8ade002c07385f30c0a11fc019800f04950026001856f00160024009808b0039004e00480030ade022400981b3006100766528ca107820e9c5ee8945193d00260048003003603bc2b7800b05da033c096800f070a0e0c01b8073003a02546898004803b01cc00182ed001603a4124813900321cbc002801b01de19c2007c085001d0026001856f0016006c27b84f900120c8470940098c0a000c27c84f70ade002c00d80090a5a384a004c01d009a00ca001c00301c20004039801b01de002405c83f901610026001801b01de0384004800100e6001415783f90221000e00180010036004c7a880251e9e136c0aa8f35061a0c5c25a806900860ff406b804e8013000c000801b004a009c0098f51024a3d3c26d815519163cd41868317001212d41fe80690085009e0018041000201cc005801b01c204941808d2701de009c1038004804f0cec07580f1029a012a001c0010016006c09580030026048c01e8c69004e02340404003803604ac0928301004a000c05640398c0e053a00bc72100bd003e02280e88017003c0058018801f003c211801701f6026c6f487130e423b8c04c4017801e001c21182c707c20242007c42300a2003c00584190032005c2c08de900e61c6c35184d708320f2c78383e706e2025470381b502620c3418880df054a168c0a9401780320f2c766400f8832002c2118019009201441b98de90b022c1a005c5af002e002c0078dfd084616a42d8853f0cca0a147c480d91b79005e00580db01ba16bc2d480588017108c00b800f1bfa3b5410782111f7a002c27b8074801f014c06d806f002e003c0238009024a00e2023c053002e003c02380db00de0c0401ccc8b18f630dc1498006801f014c06d801700ce00e4007805d20120c5c0e381c109b6402a02ec03900ce014c06e80db002e388c0e085af00b900e6033805301ba176419e80db00de108c0418f5100720e0c4a282870b4616b4280806a80cf01bc01d801480a701dc03380e100f201ec0298bda80f701bc003406780de001c0028077055e005c0338125027a007a033c0770832019a03bc017004901be00b807700de009203bc0db01ba03da037c3fd0b5a169c6d582a301b20172036c1210ac60402033c2fd044100ee003835f003d005e2d4803b0ade005c06e806d084602141c1826901b6019c6478cbd182e330461d82970a66150c63f823f18dd01ae0338ca9191e330461d8297011d019e03383a10bc232ca033ccd7082230fa00bc56f00f600ec2118419012e0384033828906e21994129806b00e602a400b857700ed005e1428f8901b21b346de84f71b8e005c037814280ef184c57c871b02121a8c78380f080d702ec0578f9700da0e0a033c60500d615bc01d842300ce024c03b8bf707422fea04bc56f1e560bfc3328289096e12d4018406b8ade00ec21182ed0a7e019e0f486650d9a2b4412c403b9bfa00ec06d814b0a1a001a01dc5b10b5e37f421182531f86095c332803b01b238741c8914500ba3e342fc81e7211e181407080670682174c76581af090e14c2033c0ef05da01cc05480671b1a01aa01dc0df1bfa0a8c2d88fc304ae094c17684230cca02bc03980a9012e423c30285f30bf203bc0708067007601ae235806b0009019e29881430276019c23240979d863734009801701c218140a1407784d20eec1dc85a900ee0dc404b8dfd0a7d025e03b82570c0a34e469086431add023e04f8373020d020605980b707c2029a025c35906b60d241bd402f9dc61c946c08ff9212e146439586310c920cb40cd83e11f22) (ReplayFast.packedGroup 4 0xec00d40078112002425a80068013002c044856f164e00247954007801615bc08e4001800a0004007800d000e0044012400785620abc00c87b9000d0046006801f00020cbc0088019015e1ee47f98007011608c2008c01f0002002c001801100a237a438987210ade0592008c00d003e0004005832f006a022c1458fe8801b0384039800b065e003c00183f9003604fc01086110b820034323869106323e447b0801901fe1cc408d400d803e006c01d800b000635f439080171f66186c05f859301ce052c5a34001801600042bb800d00e63dbc09f8014801b0384009800f001a161400c8011055a001a008c00f0562009400f832f0002015401a808b002a0084287855b0046049c024820b04120042006c01f002615dc0068003212e1c4c390861b0b2a165c30c871b0d4635f402883cb0002005408b819d221606f47d986ad023208cc04e8145018216ec0998f0706ea0122006c08b0019004e2bb85870026007c84b80f5000d004e0098fdb0ca9004e12f80e106820cbc0018001003e184c389871f0e4218c430c85db002a442c6e5811921ba1bc418a82ed0236022c1058128801f002c009800f065e0cd4055833b01d60954039400f800a007c007800101c20054001800100760d6409a86911afa1c8400b86f11f66186c693841102de)) (q (ReplayFast.packedGroup 2 0x394092807d0296025400386471f3a0042003c721036e1bc410a8b4680070004003800d003600140008003024a003c008c0731f0e016a007cd7d02d6030c00c400d8036002c002832f0002000c006805706ae1a440738d7d010d003600d800900160014197800306ae1a446be8fb3017e039c0a581468013) (ReplayFast.packedGroup 0 0x3400d80090016001400080031f66007c05f90ab01ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23514 : (runProg 6 (evenMask 217) (s23514,get4 s23514 0) p23514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h27 h36 h39 h46 h47 h62 h72 h80 h88 h91 h100 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s23514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4491 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u27 27),Z5474,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1974,Z6841,Z1974,Z1974⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z175,Z4970,Z175,Z175⟩,⟨(R Z1142 u88 88),(R (R (R Z5697 u27 27) u91 91) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2211 u47 47),(R (R Z7415 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3559⟩,⟨⟨Z460,(R Z5114 u127 127),Z460,Z460⟩,⟨(R (R Z1460 u91 91) u96 96),Z6180,(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u113 Z2511 113),Z7546,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3849⟩,⟨⟨Z594,(R Z5261 u96 96),Z594,Z594⟩,⟨(R Z1760 u100 100),(R Z6468 u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u62 Z2754 62),Z4228⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z994,(R (R Z5526 u27 27) u91 91),Z994,Z994⟩,⟨(R u36 Z2041 36),(R Z6975 u88 88),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3323⟩,⟨⟨(R u72 Z276 72),(R (R (R Z4997 u27 27) u91 91) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1196 u88 88),(R Z5838 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u36 Z2244 36),(R (R Z7436 u16 16) u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3672⟩,⟨⟨Z495,(R Z5142 u96 96),Z495,Z495⟩,⟨(R u93 Z1497 93),Z6268,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),Z7612,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3880⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5322 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u36 Z1821 36),Z6556,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u128 (R u120 Z2868 120) 128),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4907,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R (R Z5591 u27 27) u91 91),Z1019,Z1019⟩,⟨Z2140,(R (R Z7078 u16 16) u80 80),Z2140,Z2140⟩,Z3427⟩,⟨⟨(R u39 Z315 39),Z5058,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1317,Z6008,Z1317,Z1317⟩,⟨(R u109 Z2314 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3733⟩,⟨⟨Z511,Z5199,Z511,Z511⟩,⟨(R u93 Z1534 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),Z7688,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4066⟩,⟨⟨(R Z771 u80 80),Z5383,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u36 Z1837 36),Z6636,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2946,Z4348⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4931,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z5638 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,(R (R Z7300 u16 16) u80 80),Z2179,Z2179⟩,Z3493⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5083 u112 112),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1354,Z6096,Z1354,Z1354⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z7489 u88 88),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3769⟩,⟨⟨(R Z562 u91 91),Z5228,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6392,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z7776,Z2628,Z2628⟩,(R (R Z4142 u27 27) u91 91)⟩,⟨⟨Z906,Z5434,Z906,Z906⟩,⟨Z1943,(R (R Z6784 u16 16) u80 80),Z1943,Z1943⟩,(R Z3020 u60 60),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4496 u27 27) u91 91) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z968,(R Z5489 u112 112),Z968,Z968⟩,⟨(R u39 Z1983 39),Z6850,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u72 Z184 72),(R Z4978 u127 127),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1146,(R (R Z5720 u96 96) u112 112),Z1146,Z1146⟩,⟨Z2224,(R (R Z7421 u16 16) u80 80),Z2224,Z2224⟩,Z3589⟩,⟨⟨Z471,Z5120,Z471,Z471⟩,⟨(R u29 Z1475 29),Z6200,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2517 113),(R Z7568 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3855⟩,⟨⟨Z605,Z5278,Z605,Z605⟩,⟨Z1765,Z6500,Z1765,Z1765⟩,Z2770,Z4254⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4603 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R Z5535 u96 96),Z998,Z998⟩,⟨(R u45 Z2089 45),Z7009,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3331⟩,⟨⟨(R u72 Z284 72),(R Z5006 u96 96),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1200,Z5956,Z1200,Z1200⟩,⟨(R u36 Z2251 36),(R (R Z7444 u16 16) u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3682⟩,⟨⟨Z499,(R Z5160 u112 112),Z499,Z499⟩,⟨(R u29 Z1501 29),Z6288,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),(R Z7637 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3885⟩,⟨⟨(R Z692 u16 16),(R Z5335 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u36 Z1825 36),Z6580,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u128 (R u120 Z2874 120) 128),Z4318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4912,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,(R Z5599 u96 96),Z1029,Z1029⟩,⟨Z2152,(R Z7111 u88 88),Z2152,Z2152⟩,Z3452⟩,⟨⟨(R u72 Z329 72),(R Z5062 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1327,Z6024,Z1327,Z1327⟩,⟨(R u109 Z2319 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3739⟩,⟨⟨Z519,Z5208,Z519,Z519⟩,⟨(R u29 Z1557 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),Z7706,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4075 u27 27) u91 91)⟩,⟨⟨Z776,(R Z5398 u112 112),Z776,Z776⟩,⟨Z1871,Z6660,Z1871,Z1871⟩,(R u62 Z2965 62),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4947 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R (R Z5656 u27 27) u91 91) u96 96),Z1095,Z1095⟩,⟨Z2185,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2185,Z2185⟩,Z3500⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z5090 u27 27) u91 91),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1358,Z6120,Z1358,Z1358⟩,⟨(R u49 Z2493 49),Z7497,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3793⟩,⟨⟨Z567,(R Z5236 u96 96),Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6412,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2663 124),Z7800,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z4162⟩,⟨⟨Z922,(R Z5442 u127 127),Z922,Z922⟩,⟨(R Z1949 u46 46),Z6808,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R Z3051 u91 91) u127 127),(R Z4449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4519 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z984 u91 91),(R (R Z5502 u112 112) u127 127),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u39 Z1996 39),(R (R Z6932 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z227 65),Z4984,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1152,(R (R Z5737 u96 96) u127 127),Z1152,Z1152⟩,⟨Z2236,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2236,Z2236⟩,Z3614⟩,⟨⟨Z477,(R (R (R Z5127 u27 27) u91 91) u96 96),Z477,Z477⟩,⟨(R u93 Z1486 93),Z6228,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),(R Z7575 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3868⟩,⟨⟨(R Z613 u80 80),(R Z5293 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1811,Z6524,Z1811,Z1811⟩,(R Z2785 u126 126),Z4260⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1002,Z5552,Z1002,Z1002⟩,⟨(R u109 Z2110 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3339⟩,⟨⟨(R u72 Z288 72),Z5023,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1212,Z5976,Z1212,Z1212⟩,⟨(R u124 Z2271 124),(R (R Z7448 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3706⟩,⟨⟨Z503,(R Z5178 u112 112),Z503,Z503⟩,⟨(R u29 Z1505 29),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),(R Z7653 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3954 u112 112)⟩,⟨⟨(R Z719 u80 80),(R Z5347 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u36 Z1829 36),Z6596,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u128 (R u120 Z2883 120) 128),(R (R Z4324 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4921,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),(R (R Z5607 u96 96) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2159 u46 46),(R (R Z7192 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3458⟩,⟨⟨Z340,(R Z5068 u112 112),Z340,Z340⟩,⟨Z1335,Z6064,Z1335,Z1335⟩,⟨(R u109 Z2325 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3759⟩,⟨⟨Z542,Z5213,Z542,Z542⟩,⟨(R u93 Z1593 93),(R Z6356 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),Z7735,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4094⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5419 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1905 109),Z6696,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2982,(R Z4377 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4954 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z5673 u27 27) u91 91),Z1107,Z1107⟩,⟨Z2189,(R (R Z7403 u16 16) u80 80),Z2189,Z2189⟩,Z3506⟩,⟨⟨(R u1 Z420 1),(R Z5097 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1425,Z6136,Z1425,Z1425⟩,⟨(R u49 Z2497 49),(R Z7506 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3811⟩,⟨⟨Z574,(R Z5242 u112 112),Z574,Z574⟩,⟨Z1712,Z6428,Z1712,Z1712⟩,(R u49 Z2682 49),Z4203⟩,⟨⟨Z927,(R (R Z5448 u27 27) u91 91),Z927,Z927⟩,⟨Z1961,(R Z6821 u88 88),Z1961,Z1961⟩,(R u128 (R u124 Z3084 124) 128),(R (R (R Z4470 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4529 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R Z5516 u112 112),Z989,Z989⟩,⟨Z2030,(R (R Z6940 u16 16) u80 80),Z2030,Z2030⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z265,(R (R (R Z4991 u27 27) u91 91) u96 96),Z265,Z265⟩,⟨Z1167,(R Z5797 u112 112),Z1167,Z1167⟩,⟨Z2240,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2240,Z2240⟩,Z3620⟩,⟨⟨Z488,(R (R (R Z5133 u27 27) u91 91) u112 112),Z488,Z488⟩,⟨(R u93 Z1492 93),Z6252,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),Z7582,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3876⟩,⟨⟨(R Z617 u80 80),Z5314,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1815 u100 100),Z6540,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u39 Z2807 39),(R Z4272 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4676 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1007,(R Z5571 u127 127),Z1007,Z1007⟩,⟨(R u109 Z2122 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3375⟩,⟨⟨Z292,(R Z5041 u127 127),Z292,Z292⟩,⟨(R u93 Z1287 93),Z5992,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R Z7453 u16 16) u80 80),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3712⟩,⟨⟨Z507,Z5194,Z507,Z507⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6312 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2576 49),(R Z7667 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4054⟩,⟨⟨Z724,(R (R (R Z5358 u27 27) u91 91) u112 112),Z724,Z724⟩,⟨(R u36 Z1833 36),Z6616,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u49 Z2902 49),Z4336⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4925 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),(R Z5624 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2173,(R (R Z7200 u16 16) u80 80),Z2173,Z2173⟩,Z3465⟩,⟨⟨(R u72 Z383 72),Z5075,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1345,Z6076,Z1345,Z1345⟩,⟨(R u109 Z2364 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3763⟩,⟨⟨Z551,Z5222,Z551,Z551⟩,⟨(R (R Z1630 u16 16) u64 64),Z6376,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),Z7749,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4117 u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1934,(R (R Z6780 u16 16) u80 80),Z1934,Z1934⟩,Z2992,(R (R Z4424 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4960,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1119,(R (R Z5687 u27 27) u91 91),Z1119,Z1119⟩,⟨Z2199,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2199,Z2199⟩,Z3545⟩,⟨⟨(R u65 Z446 65),Z5106,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1453,Z6164,Z1453,Z1453⟩,⟨(R u113 Z2507 113),Z7522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3830⟩,⟨⟨Z581,(R (R Z5251 u27 27) u91 91),Z581,Z581⟩,⟨Z1737,(R Z6452 u88 88),Z1737,Z1737⟩,(R u62 Z2742 62),(R Z4212 u96 96)⟩,⟨⟨Z932,(R Z5457 u96 96),Z932,Z932⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,(R u128 (R u124 Z3091 124) 128),(R (R Z4479 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4493 u27 27) u91 91) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z959,Z5475,Z959,Z959⟩,⟨Z1975,Z6842,Z1975,Z1975⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u72 Z178 72),Z4972,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z5701 u27 27) u91 91) u112 112) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2217,(R (R Z7416 u16 16) u80 80),Z2217,Z2217⟩,Z3566⟩,⟨⟨Z465,(R (R Z5115 u27 27) u91 91),Z465,Z465⟩,⟨(R u29 Z1468 29),Z6184,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),Z7547,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3850⟩,⟨⟨Z595,(R Z5262 u96 96),Z595,Z595⟩,⟨(R Z1761 u100 100),(R Z6476 u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2757 u56 56),Z4232⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4597,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,(R (R (R Z5527 u27 27) u91 91) u112 112),Z995,Z995⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6992,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,Z3325⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5001 u27 27) u91 91) u127 127),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1197 u88 88),(R Z5842 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2246,(R (R Z7437 u16 16) u80 80),Z2246,Z2246⟩,Z3675⟩,⟨⟨Z496,(R (R Z5143 u96 96) u112 112),Z496,Z496⟩,⟨(R u93 Z1498 93),Z6272,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),Z7614,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3881⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5326 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u36 Z1822 36),Z6560,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u120 Z2869 120),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4908,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5592 u27 27) u91 91),Z1023,Z1023⟩,⟨Z2144,(R (R Z7080 u16 16) u80 80),Z2144,Z2144⟩,Z3430⟩,⟨⟨(R u39 Z318 39),Z5059,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1321,Z6012,Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3735⟩,⟨⟨Z512,Z5202,Z512,Z512⟩,⟨Z1553,(R (R Z6328 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2587 49),Z7690,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4070⟩,⟨⟨(R Z772 u80 80),Z5384,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u36 Z1838 36),Z6640,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u62 Z2952 62),(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4936 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),(R Z5642 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2182,(R (R Z7305 u16 16) u80 80),Z2182,Z2182⟩,Z3495⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5087 u127 127),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1355,Z6108,Z1355,Z1355⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z7490,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3771⟩,⟨⟨(R Z563 u91 91),(R Z5230 u112 112),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6396,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7797,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,(R (R Z4143 u27 27) u91 91)⟩,⟨⟨Z907,Z5436,Z907,Z907⟩,⟨(R Z1945 u46 46),(R (R Z6786 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R Z3023 u27 27) u60 60),Z4441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4510 u27 27) u91 91) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z5493 u127 127),Z969,Z969⟩,⟨(R u39 Z1984 39),Z6856,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z191 u100 100),(R (R Z4979 u27 27) u91 91),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R Z1147 u88 88),(R (R Z5724 u96 96) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2230,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2230,Z2230⟩,Z3591⟩,⟨⟨Z472,Z5121,Z472,Z472⟩,⟨(R (R u29 Z1483 29) u61 61),Z6204,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2518 113),(R Z7570 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3857⟩,⟨⟨Z606,Z5279,Z606,Z606⟩,⟨(R u39 (R u36 Z1770 36) 39),Z6504,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,(R u120 Z2772 120),Z4256⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4604 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5536 u96 96),Z999,Z999⟩,⟨(R u45 Z2095 45),Z7011,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3333⟩,⟨⟨(R u72 Z285 72),(R (R Z5007 u96 96) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1202,Z5960,Z1202,Z1202⟩,⟨(R u36 Z2253 36),(R (R Z7445 u16 16) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3684⟩,⟨⟨Z500,(R Z5164 u127 127),Z500,Z500⟩,⟨(R u29 Z1502 29),(R (R Z6293 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),(R Z7645 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3886⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5340 u27 27) u91 91),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u36 Z1826 36),Z6584,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u128 (R u120 Z2877 120) 128),Z4319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4914,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R Z5601 u96 96),Z1030,Z1030⟩,⟨Z2156,Z7130,Z2156,Z2156⟩,Z3454⟩,⟨⟨(R u72 Z331 72),Z5064,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1328,Z6048,Z1328,Z1328⟩,⟨(R u109 Z2320 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3741⟩,⟨⟨Z525,Z5209,Z525,Z525⟩,⟨(R u29 Z1567 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2591 49),Z7714,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z4077 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5403 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6676,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R Z2970 u60 60),Z4369⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4951 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,(R (R (R Z5657 u27 27) u91 91) u96 96),Z1098,Z1098⟩,⟨Z2186,(R (R Z7400 u16 16) u80 80),Z2186,Z2186⟩,Z3501⟩,⟨⟨Z406,(R Z5091 u96 96),Z406,Z406⟩,⟨Z1359,(R Z6124 u88 88),Z1359,Z1359⟩,⟨(R u49 Z2494 49),(R Z7501 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3794⟩,⟨⟨Z568,Z5238,Z568,Z568⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7801,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z4190⟩,⟨⟨Z923,(R (R (R Z5443 u27 27) u91 91) u96 96),Z923,Z923⟩,⟨(R Z1950 u46 46),Z6810,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u128 (R u124 Z3079 124) 128),(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4520 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,(R (R Z5509 u27 27) u91 91),Z985,Z985⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z244,Z4985,Z244,Z244⟩,⟨Z1154,(R (R Z5738 u96 96) u112 112),Z1154,Z1154⟩,⟨Z2237,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2237,Z2237⟩,Z3615⟩,⟨⟨Z478,(R (R Z5129 u27 27) u91 91),Z478,Z478⟩,⟨(R u93 Z1488 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),Z7578,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3873⟩,⟨⟨(R Z614 u80 80),(R Z5297 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6528,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2787,Z4262⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4655 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R Z5554 u112 112),Z1004,Z1004⟩,⟨(R u109 Z2115 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3351⟩,⟨⟨(R u72 Z289 72),(R Z5028 u127 127),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5980,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2272,(R (R Z7449 u16 16) u80 80),Z2272,Z2272⟩,Z3707⟩,⟨⟨Z504,(R Z5182 u127 127),Z504,Z504⟩,⟨(R u29 Z1506 29),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2557 113),(R Z7660 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3970 u127 127)⟩,⟨⟨(R Z720 u80 80),(R Z5351 u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u36 Z1830 36),Z6604,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u120 (R Z2889 u88 88) 120),(R Z4325 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4922,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),Z5618,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2162 u46 46),(R (R Z7193 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3460⟩,⟨⟨Z343,(R Z5072 u127 127),Z343,Z343⟩,⟨Z1336,Z6068,Z1336,Z1336⟩,⟨(R u109 Z2328 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3760⟩,⟨⟨Z543,Z5215,Z543,Z543⟩,⟨(R Z1627 u16 16),Z6360,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2605 113),Z7741,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4099⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),Z6704,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2986 124),Z4385⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4955 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,(R (R Z5674 u27 27) u91 91),Z1108,Z1108⟩,⟨Z2193,(R (R Z7404 u16 16) u80 80),Z2193,Z2193⟩,Z3525⟩,⟨⟨(R u1 Z421 1),(R Z5101 u127 127),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1427,Z6144,Z1427,Z1427⟩,⟨(R u49 Z2502 49),(R Z7509 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3813⟩,⟨⟨Z575,(R Z5246 u127 127),Z575,Z575⟩,⟨(R u36 Z1723 36),Z6436,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u113 Z2708 113),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨Z929,(R (R (R Z5449 u27 27) u91 91) u112 112),Z929,Z929⟩,⟨Z1962,(R Z6826 u88 88),Z1962,Z1962⟩,(R u128 (R u124 Z3085 124) 128),(R (R (R Z4471 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4532 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R (R (R Z5521 u27 27) u91 91) u96 96),Z990,Z990⟩,⟨(R u39 (R u36 Z2031 36) 39),(R (R Z6944 u16 16) u80 80),(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z267,(R (R Z4993 u27 27) u91 91),Z267,Z267⟩,⟨Z1172,(R Z5801 u127 127),Z1172,Z1172⟩,⟨Z2241,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2241,Z2241⟩,Z3635⟩,⟨⟨Z489,(R (R (R Z5137 u27 27) u91 91) u127 127),Z489,Z489⟩,⟨(R u93 Z1493 93),Z6256,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),Z7590,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3877⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5315 u27 27) u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1817 u103 103),Z6544,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2817 120),Z4280⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4904,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R Z5576 u127 127),Z1008,Z1008⟩,⟨Z2136,(R (R Z7073 u16 16) u80 80),Z2136,Z2136⟩,Z3380⟩,⟨⟨Z293,(R Z5046 u127 127),Z293,Z293⟩,⟨Z1307,Z5996,Z1307,Z1307⟩,⟨(R u45 Z2306 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3716⟩,⟨⟨Z508,Z5195,Z508,Z508⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6316 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2577 49),(R Z7668 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4062⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5366 u96 96),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u36 Z1834 36),Z6620,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u49 Z2907 49),Z4343⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4926 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z5632,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2176,(R Z7203 u88 88),Z2176,Z2176⟩,Z3488⟩,⟨⟨(R u72 Z386 72),(R (R Z5076 u27 27) u91 91),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1347,Z6080,Z1347,Z1347⟩,⟨(R u109 Z2421 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3764⟩,⟨⟨Z556,(R (R Z5223 u27 27) u91 91),Z556,Z556⟩,⟨(R (R Z1631 u16 16) u64 64),Z6380,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2615 113),Z7750,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4124⟩,⟨⟨Z883,(R Z5430 u127 127),Z883,Z883⟩,⟨Z1936,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1936,Z1936⟩,Z2999,(R Z4425 u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4965 u127 127),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1128,(R (R (R Z5688 u27 27) u91 91) u112 112),Z1128,Z1128⟩,⟨Z2203,(R (R Z7412 u16 16) u80 80),Z2203,Z2203⟩,Z3546⟩,⟨⟨(R u65 Z447 65),Z5108,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1454 124),Z6172,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2508 113),Z7524,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3842⟩,⟨⟨Z585,(R (R (R Z5253 u27 27) u91 91) u112 112),Z585,Z585⟩,⟨Z1755,(R Z6456 u88 88),Z1755,Z1755⟩,(R u62 Z2743 62),Z4219⟩,⟨⟨Z933,(R Z5458 u96 96),Z933,Z933⟩,⟨Z1971,Z6833,Z1971,Z1971⟩,(R u124 Z3092 124),(R (R Z4480 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4494 u27 27) u91 91) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z960 u27 27),(R Z5476 u112 112),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1976,Z6848,Z1976,Z1976⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u72 Z179 72),Z4973,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1144 u88 88),(R Z5718 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2220,(R (R Z7417 u16 16) u80 80),Z2220,Z2220⟩,Z3581⟩,⟨⟨Z466,(R Z5116 u96 96),Z466,Z466⟩,⟨(R u29 Z1471 29),Z6192,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2514 113),Z7548,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3852⟩,⟨⟨Z599,(R (R Z5263 u96 96) u112 112),Z599,Z599⟩,⟨(R Z1762 u100 100),(R Z6480 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u120 Z2763 120),(R Z4235 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,(R (R (R Z5531 u27 27) u91 91) u127 127),Z996,Z996⟩,⟨Z2083,Z6994,Z2083,Z2083⟩,Z3327⟩,⟨⟨Z281,(R Z5003 u96 96),Z281,Z281⟩,⟨(R Z1198 u88 88),(R (R Z5846 u112 112) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u36 Z2247 36),(R (R Z7438 u16 16) u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3677⟩,⟨⟨Z497,(R (R Z5147 u96 96) u127 127),Z497,Z497⟩,⟨(R u93 Z1499 93),Z6280,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),(R Z7633 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3882⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5328 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u36 Z1823 36),Z6572,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u128 (R u120 Z2871 120) 128),Z4313⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4909 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R (R (R Z5593 u27 27) u91 91) u112 112),Z1024,Z1024⟩,⟨Z2146,Z7088,Z2146,Z2146⟩,Z3434⟩,⟨⟨(R u39 Z320 39),Z5060,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1322,Z6016,Z1322,Z1322⟩,⟨(R u109 Z2316 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3737⟩,⟨⟨Z513,(R Z5203 u112 112),Z513,Z513⟩,⟨(R u29 Z1555 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z7691,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4072⟩,⟨⟨(R Z773 u80 80),(R Z5385 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u36 Z1839 36),Z6644,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u62 Z2953 62),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4937,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),(R (R Z5646 u112 112) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2183,(R Z7308 u88 88),Z2183,Z2183⟩,Z3496⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5088,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1356,(R (R Z6109 u16 16) u80 80),Z1356,Z1356⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z7494,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3773⟩,⟨⟨(R Z564 u91 91),(R Z5234 u127 127),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6404 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7798,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,(R (R Z4144 u27 27) u91 91)⟩,⟨⟨Z920,Z5437,Z920,Z920⟩,⟨(R Z1946 u46 46),(R (R Z6787 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u124 Z3028 124),Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4511 u27 27) u91 91) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,(R Z5494 u112 112),Z981,Z981⟩,⟨(R u39 Z1987 39),Z6857,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u1 Z195 1),(R Z4980 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R Z5732 u96 96),Z1148,Z1148⟩,⟨Z2233,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2233,Z2233⟩,Z3595⟩,⟨⟨Z475,(R Z5122 u112 112),Z475,Z475⟩,⟨(R u93 Z1484 93),Z6208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),(R Z7571 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3861⟩,⟨⟨Z611,(R Z5280 u112 112),Z611,Z611⟩,⟨(R u39 Z1782 39),Z6508,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u120 Z2773 120),Z4258⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4620 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1000,(R (R Z5537 u96 96) u112 112),Z1000,Z1000⟩,⟨(R u45 Z2096 45),Z7016,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3335⟩,⟨⟨(R u72 Z286 72),(R (R Z5011 u96 96) u127 127),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1203,Z5964,Z1203,Z1203⟩,⟨Z2255,(R (R Z7446 u16 16) u80 80),Z2255,Z2255⟩,Z3697⟩,⟨⟨Z501,(R Z5173 u112 112),Z501,Z501⟩,⟨(R u29 Z1503 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2554 113),(R Z7646 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3910⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5343,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u36 Z1827 36),Z6588,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u120 Z2878 120),Z4320⟩⟩,⟨⟨⟨Z87,Z4915,Z87,Z87⟩,⟨Z1031,(R Z5602 u96 96),Z1031,Z1031⟩,⟨(R Z2157 u46 46),Z7154,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3455⟩,⟨⟨(R u72 Z332 72),Z5066,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1330,Z6052,Z1330,Z1330⟩,⟨(R u109 Z2322 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3756⟩,⟨⟨(R Z536 u27 27),(R (R Z5210 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1568 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),Z7733,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4086⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5407 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6680,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u124 Z2975 124),(R (R Z4373 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4952,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,(R (R (R (R Z5658 u27 27) u91 91) u96 96) u112 112),Z1099,Z1099⟩,⟨Z2187,(R (R Z7401 u16 16) u80 80),Z2187,Z2187⟩,Z3503⟩,⟨⟨(R u1 Z408 1),Z5093,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z6128,Z1413,Z1413⟩,⟨(R u49 Z2495 49),(R Z7503 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3800⟩,⟨⟨Z569,Z5240,Z569,Z569⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2667 120),Z7818,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z4195⟩,⟨⟨Z924,(R (R Z5445 u27 27) u91 91),Z924,Z924⟩,⟨Z1951,Z6812,Z1951,Z1951⟩,(R u124 Z3082 124),(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4527 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u91 91),(R Z5510 u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6936 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨Z247,(R Z4986 u112 112),Z247,Z247⟩,⟨Z1155,(R (R Z5742 u96 96) u127 127),Z1155,Z1155⟩,⟨Z2238,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2238,Z2238⟩,Z3618⟩,⟨⟨Z483,(R (R Z5131 u27 27) u91 91),Z483,Z483⟩,⟨(R u93 Z1489 93),Z6244,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),Z7580,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3874⟩,⟨⟨Z615,(R (R Z5306 u112 112) u127 127),Z615,Z615⟩,⟨(R (R Z1813 u100 100) u103 103),Z6533,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u39 Z2801 39),(R (R Z4266 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4656 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z5558 u127 127),Z1005,Z1005⟩,⟨(R u109 Z2116 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3352⟩,⟨⟨Z290,Z5036,Z290,Z290⟩,⟨(R Z1278 u27 27),(R Z5984 u88 88),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u124 Z2278 124),(R (R Z7450 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3708⟩,⟨⟨Z505,(R (R Z5186 u112 112) u127 127),Z505,Z505⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6308 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2558 113),(R Z7661 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4050⟩,⟨⟨(R Z721 u80 80),(R (R Z5354 u27 27) u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u36 Z1831 36),Z6608,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u49 Z2895 49),(R Z4327 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4923,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1039,Z5619,Z1039,Z1039⟩,⟨Z2164,(R (R Z7195 u16 16) u80 80),Z2164,Z2164⟩,Z3462⟩,⟨⟨(R Z352 u103 103),Z5073,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,Z6072,Z1341,Z1341⟩,⟨(R u109 Z2360 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3761⟩,⟨⟨Z545,Z5216,Z545,Z545⟩,⟨(R Z1628 u64 64),Z6364,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2612 113),Z7742,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4100⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5424,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1920 u103 103),(R (R Z6749 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2987 124),(R Z4403 u112 112)⟩⟩,⟨⟨⟨Z139,Z4957,Z139,Z139⟩,⟨Z1111,(R (R (R Z5675 u27 27) u91 91) u112 112),Z1111,Z1111⟩,⟨Z2197,(R (R Z7405 u16 16) u80 80),Z2197,Z2197⟩,Z3533⟩,⟨⟨(R u65 Z434 65),(R (R Z5103 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,Z6148,Z1430,Z1430⟩,⟨(R u49 Z2505 49),(R Z7510 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3817⟩,⟨⟨Z579,(R (R (R Z5247 u27 27) u91 91) u96 96),Z579,Z579⟩,⟨Z1729,Z6440,Z1729,Z1729⟩,Z2731,(R Z4210 u96 96)⟩,⟨⟨Z930,(R (R (R Z5453 u27 27) u91 91) u127 127),Z930,Z930⟩,⟨Z1963,Z6829,Z1963,Z1963⟩,(R u128 (R u124 Z3089 124) 128),(R (R (R Z4472 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4535 u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R (R Z5523 u27 27) u91 91),Z991,Z991⟩,⟨(R u39 Z2032 39),Z6952,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3317⟩,⟨⟨(R Z270 u8 8),(R (R Z4995 u27 27) u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1193,(R Z5802 u112 112),Z1193,Z1193⟩,⟨Z2242,(R (R Z7434 u16 16) u80 80),Z2242,Z2242⟩,Z3656⟩,⟨⟨Z491,(R Z5139 u96 96),Z491,Z491⟩,⟨(R u93 Z1495 93),Z6260,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),Z7591,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3878⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5320,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u36 Z1819 36),Z6548,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u120 Z2820 120),Z4288⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4905,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,(R (R (R Z5587 u27 27) u91 91) u96 96),Z1009,Z1009⟩,⟨Z2138,(R (R Z7074 u16 16) u80 80),Z2138,Z2138⟩,Z3413⟩,⟨⟨Z298,(R (R Z5050 u112 112) u127 127),Z298,Z298⟩,⟨Z1310,Z6000,Z1310,Z1310⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R Z7455 u16 16) u80 80),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,Z3718⟩,⟨⟨Z509,(R (R Z5196 u27 27) u91 91),Z509,Z509⟩,⟨(R u93 Z1531 93),(R (R Z6320 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),(R Z7669 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4064⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5367 u96 96),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u36 Z1835 36),Z6624,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u113 Z2933 113),Z4344⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4928,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1065,(R Z5633 u112 112),Z1065,Z1065⟩,⟨Z2177,(R (R Z7297 u16 16) u80 80),Z2177,Z2177⟩,Z3489⟩,⟨⟨(R u72 Z392 72),(R Z5077 u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1350,Z6084,Z1350,Z1350⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z7484 u16 16) u80 80),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3765⟩,⟨⟨(R Z559 u91 91),(R Z5224 u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6384,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),Z7769,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4137⟩,⟨⟨Z894,(R (R Z5431 u27 27) u91 91),Z894,Z894⟩,⟨Z1937,(R (R Z6782 u16 16) u80 80),Z1937,Z1937⟩,Z3011,(R Z4427 u96 96)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4967 u27 27) u91 91),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1139,(R (R (R Z5692 u27 27) u91 91) u127 127),Z1139,Z1139⟩,⟨Z2205,(R (R Z7413 u16 16) u80 80),Z2205,Z2205⟩,Z3547⟩,⟨⟨Z455,Z5109,Z455,Z455⟩,⟨(R u124 Z1455 124),(R (R Z6173 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2509 113),Z7525,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3843⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5257 u27 27) u91 91) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1756,(R Z6460 u88 88),Z1756,Z1756⟩,(R u62 Z2751 62),Z4220⟩,⟨⟨Z934,(R (R Z5459 u96 96) u112 112),Z934,Z934⟩,⟨Z1972,Z6839,Z1972,Z1972⟩,(R u124 Z3093 124),(R (R Z4487 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4495 u27 27) u91 91) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z962 u27 27),(R Z5480 u127 127),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u39 Z1980 39),Z6849,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u124 Z3098 124)⟩,⟨⟨Z181,(R Z4974 u112 112),Z181,Z181⟩,⟨(R Z1145 u88 88),(R Z5719 u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2223,(R (R Z7419 u16 16) u80 80),Z2223,Z2223⟩,Z3582⟩,⟨⟨Z470,Z5118,Z470,Z470⟩,⟨(R u29 Z1473 29),Z6196,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2516 113),(R Z7567 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3854⟩,⟨⟨Z600,(R (R Z5267 u96 96) u127 127),Z600,Z600⟩,⟨Z1763,Z6496,Z1763,Z1763⟩,(R u120 Z2764 120),(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4602 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R Z5533 u96 96),Z997,Z997⟩,⟨(R u45 Z2084 45),Z7002,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3328⟩,⟨⟨Z282,(R Z5005 u96 96),Z282,Z282⟩,⟨(R Z1199 u88 88),(R (R Z5856 u112 112) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2249,(R (R Z7442 u16 16) u80 80),Z2249,Z2249⟩,Z3680⟩,⟨⟨Z498,Z5159,Z498,Z498⟩,⟨Z1500,Z6284,Z1500,Z1500⟩,⟨(R u113 Z2551 113),(R Z7635 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3884⟩,⟨⟨Z671,(R Z5329 u96 96),Z671,Z671⟩,⟨(R u36 Z1824 36),Z6576,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u120 Z2872 120),Z4315⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4910 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R (R (R Z5597 u27 27) u91 91) u127 127),Z1025,Z1025⟩,⟨Z2151,Z7100,Z2151,Z2151⟩,Z3451⟩,⟨⟨(R u72 Z328 72),(R (R Z5061 u27 27) u91 91),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1323,Z6020,Z1323,Z1323⟩,⟨(R u109 Z2318 109),(R (R Z7461 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3738⟩,⟨⟨Z517,(R Z5207 u127 127),Z517,Z517⟩,⟨(R u29 Z1556 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z7705,(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z4074 u27 27) u91 91)⟩,⟨⟨(R Z774 u80 80),(R Z5389 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u36 Z1840 36),Z6648,(R u36 Z1840 36),(R u36 Z1840 36)⟩,(R u62 Z2963 62),(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4943,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5654 u27 27) u91 91) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2184,(R (R Z7398 u16 16) u80 80),Z2184,Z2184⟩,Z3498⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z5089,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1357,(R (R Z6112 u16 16) u80 80),Z1357,Z1357⟩,⟨(R u49 Z2490 49),Z7495,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3774⟩,⟨⟨Z565,(R (R Z5235 u27 27) u91 91),Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2661 120),Z7799,(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z4146 u96 96)⟩,⟨⟨Z921,(R Z5438 u112 112),Z921,Z921⟩,⟨(R Z1948 u46 46),(R (R Z6791 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u124 Z3033 124),Z4445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4512 u27 27) u91 91) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z983 u91 91),(R Z5498 u127 127),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u39 Z1993 39),Z6863,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z221 65),Z4982,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1149,(R (R Z5733 u96 96) u112 112),Z1149,Z1149⟩,⟨Z2235,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2235,Z2235⟩,Z3613⟩,⟨⟨Z476,(R Z5126 u127 127),Z476,Z476⟩,⟨(R u93 Z1485 93),Z6224,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2521 113),(R Z7572 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3866⟩,⟨⟨(R Z612 u80 80),(R Z5284 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u39 Z1783 39),Z6520,(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u120 Z2776 120),Z4259⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1001,(R (R Z5541 u96 96) u127 127),Z1001,Z1001⟩,⟨Z2107,Z7017,Z2107,Z2107⟩,Z3337⟩,⟨⟨(R u72 Z287 72),Z5022,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1206,(R (R Z5972 u16 16) u80 80),Z1206,Z1206⟩,⟨(R u36 Z2260 36),(R (R Z7447 u16 16) u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3704⟩,⟨⟨Z502,(R Z5177 u127 127),Z502,Z502⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6300 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2555 113),(R Z7652 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3918⟩,⟨⟨(R Z718 u80 80),Z5346,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u36 Z1828 36),Z6592,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u128 (R u120 Z2880 120) 128),(R (R Z4322 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4920 u127 127),Z88,Z88⟩,⟨(R Z1036 u88 88),(R (R Z5603 u96 96) u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2158 u46 46),(R (R Z7173 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3456⟩,⟨⟨(R u72 Z334 72),Z5067,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1332,(R Z6056 u88 88),Z1332,Z1332⟩,⟨(R u109 Z2323 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3758⟩,⟨⟨Z539,(R Z5211 u96 96),Z539,Z539⟩,⟨(R u29 Z1569 29),Z6352,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),Z7734,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4088⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5411 u112 112) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6692,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u124 Z2976 124),(R (R Z4374 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4953,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,(R (R (R (R Z5662 u27 27) u91 91) u96 96) u127 127),Z1105,Z1105⟩,⟨Z2188,(R (R Z7402 u16 16) u80 80),Z2188,Z2188⟩,Z3505⟩,⟨⟨(R u1 Z415 1),Z5096,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1424,Z6132,Z1424,Z1424⟩,⟨(R u49 Z2496 49),(R Z7505 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3810⟩,⟨⟨Z573,Z5241,Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6424,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z7819,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z4201⟩,⟨⟨Z926,(R (R Z5447 u27 27) u91 91),Z926,Z926⟩,⟨Z1956,(R Z6819 u88 88),Z1956,Z1956⟩,(R u128 (R u124 Z3083 124) 128),(R (R (R Z4469 u27 27) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4528 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z988 u91 91),Z5512,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6937 u16 16) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z256,(R Z4990 u127 127),Z256,Z256⟩,⟨Z1158,(R (R (R Z5746 u96 96) u112 112) u127 127),Z1158,Z1158⟩,⟨Z2239,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2239,Z2239⟩,Z3619⟩,⟨⟨Z486,(R (R Z5132 u27 27) u91 91),Z486,Z486⟩,⟨(R u93 Z1490 93),(R Z6248 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),Z7581,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3875⟩,⟨⟨(R Z616 u80 80),Z5313,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6536,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u39 Z2804 39),(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4672 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,(R Z5567 u112 112),Z1006,Z1006⟩,⟨(R u109 Z2121 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3373⟩,⟨⟨Z291,(R Z5037 u112 112),Z291,Z291⟩,⟨(R u93 Z1286 93),Z5988,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 Z2284 124),(R (R Z7451 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3710⟩,⟨⟨Z506,Z5193,Z506,Z506⟩,⟨(R u29 Z1508 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2575,(R Z7662 u88 88),Z2575,Z2575⟩,Z4053⟩,⟨⟨Z722,(R (R Z5357 u27 27) u91 91),Z722,Z722⟩,⟨(R u36 Z1832 36),Z6612,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u49 Z2901 49),(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4924,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),(R Z5620 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2170,(R (R Z7196 u16 16) u80 80),Z2170,Z2170⟩,Z3464⟩,⟨⟨(R u72 Z380 72),Z5074,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1344,Z6074,Z1344,Z1344⟩,⟨(R u109 Z2362 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3762⟩,⟨⟨Z547,(R Z5221 u127 127),Z547,Z547⟩,⟨(R (R Z1629 u16 16) u64 64),Z6368,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),Z7748,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4104 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5425,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1924,(R (R Z6764 u16 16) u80 80),Z1924,Z1924⟩,(R u124 Z2988 124),(R (R Z4422 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,Z4959,Z141,Z141⟩,⟨Z1114,(R (R (R Z5679 u27 27) u91 91) u127 127),Z1114,Z1114⟩,⟨Z2198,(R (R Z7409 u16 16) u80 80),Z2198,Z2198⟩,Z3540⟩,⟨⟨(R u65 Z441 65),(R Z5104 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1437 u27 27) u60 60),Z6156,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u113 Z2506 113),Z7516,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3823⟩,⟨⟨Z580,(R (R Z5249 u27 27) u91 91),Z580,Z580⟩,⟨Z1730,Z6444,Z1730,Z1730⟩,Z2734,(R Z4211 u96 96)⟩,⟨⟨Z931,(R Z5455 u96 96),Z931,Z931⟩,⟨Z1967,Z6830,Z1967,Z1967⟩,(R u128 (R u124 Z3090 124) 128),(R (R Z4477 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4550 u96 96) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R (R Z5525 u27 27) u91 91),Z993,Z993⟩,⟨(R u39 (R u36 Z2035 36) 39),(R Z6974 u88 88),(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,Z3318⟩,⟨⟨(R u72 Z275 72),(R (R Z4996 u27 27) u91 91),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1195 u88 88),(R (R Z5810 u112 112) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2243,(R (R Z7435 u16 16) u80 80),Z2243,Z2243⟩,Z3671⟩,⟨⟨Z492,(R Z5141 u96 96),Z492,Z492⟩,⟨(R u93 Z1496 93),Z6264,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),Z7605,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3879⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5321,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u36 Z1820 36),Z6552,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2839 u103 103) u127 127),(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4906,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R (R Z5589 u27 27) u91 91),Z1018,Z1018⟩,⟨Z2139,(R (R Z7076 u16 16) u80 80),Z2139,Z2139⟩,Z3417⟩,⟨⟨Z300,Z5057,Z300,Z300⟩,⟨Z1311,Z6004,Z1311,Z1311⟩,⟨(R u109 Z2313 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3719⟩,⟨⟨Z510,(R Z5197 u96 96),Z510,Z510⟩,⟨(R u93 Z1532 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2579 49),(R Z7675 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4065⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5368 u96 96) u112 112),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u36 Z1836 36),Z6632,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2942,Z4347⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4930,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R Z5637 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2178,(R (R Z7298 u16 16) u80 80),Z2178,Z2178⟩,Z3491⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5079,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1353,Z6088,Z1353,Z1353⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R Z7486 u16 16) u80 80),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3767⟩,⟨⟨(R Z561 u91 91),Z5226,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1659,Z6388,Z1659,Z1659⟩,⟨(R u113 Z2617 113),Z7770,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4138⟩,⟨⟨Z905,(R Z5432 u96 96),Z905,Z905⟩,⟨Z1940,(R (R Z6783 u16 16) u80 80),Z1940,Z1940⟩,Z3016,Z4435⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4968 u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1140,(R (R (R Z5693 u27 27) u91 91) u112 112),Z1140,Z1140⟩,⟨Z2209,(R (R Z7414 u16 16) u80 80),Z2209,Z2209⟩,Z3555⟩,⟨⟨Z459,(R Z5110 u112 112),Z459,Z459⟩,⟨(R u124 Z1459 124),(R (R Z6176 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2510 113),Z7532,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3847⟩,⟨⟨Z593,(R Z5259 u96 96),Z593,Z593⟩,⟨(R Z1759 u100 100),(R Z6464 u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u62 Z2752 62),Z4227⟩,⟨⟨(R Z957 u27 27),(R (R Z5463 u96 96) u127 127),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1973,Z6840,Z1973,Z1973⟩,(R u124 Z3094 124),(R (R Z4488 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23514 ok23514)
