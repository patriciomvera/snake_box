import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s26601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 8264961087021922041886) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 1008923970718318670) (lf 565315) (lf 565315)) (node (lf 7047028777) (lf 90169483231246) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476787339) (lf 117653516173379) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 5100863528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1130538755930636302) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 134151425392676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570207763) (lf 9664315408) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 131952938975276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 137999715532836) (lf 5839167561) (lf 5839167561)) (node (lf 3350935) (lf 9002758795676143108132) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551489900678) (lf 7896017197248293535772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11584834534455200006170) (lf 12214435894) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668560) (lf 1071964473856475204) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375425) (lf 7305793459875714990136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 10603823134) (lf 57728185999397) (lf 57728185999397)) (node (lf 125357547602052) (lf 16845471756) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194605) (lf 7674593210272011567118) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293082253) (lf 702640711539064848) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695688745) (lf 14362001448) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843385361) (lf 1130531059751780372) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852433461) (lf 15972810800) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 94568200896536) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 11677532206) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1130504672680280102) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 9002902910864219226148) (lf 3277077) (lf 3277077))) (node (node (lf 10478164998020038606868) (lf 1008892084881031196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 105558351380544) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 140754334302278) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 1153055657374416952) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 13086818344) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 864785690750451752) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874311) (lf 1062934733606715404) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 127553281785876) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81605370723237347941498886) (lf 954842291477217296) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494649641645356941328) (lf 8264952087519248678956) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14430134419) (lf 1130537656955863062) (lf 14430134419) (lf 14430134419)) (node (lf 135805122822326) (lf 130855037943876) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7822230220957885309074) (lf 8265096191712208519192) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 123156980039726) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 138001057775664) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 9002893904764476096550) (lf 3195173) (lf 3195173))) (node (node (lf 855771350710796430) (lf 819741997224230942) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 131954281152576) (lf 12685058205) (lf 12685058205)) (node (lf 15638241445) (lf 1130538761970434152) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 9002947965552190685254) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763674276) (lf 819754091852234792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51132458639373) (lf 137998239137806) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695729) (lf 135249997512726) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898509) (lf 8264925050528321617936) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864341) (lf 954857684640301100) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 16846028880) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 208914994659388) (lf 130857453863016) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 100615985504407) (lf 864776894657396764) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 12080218164) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338135) (lf 1130512370469748792) (lf 6510338135) (lf 6510338135)) (node (lf 3359023) (lf 1062958370958917680) (lf 3359023) (lf 3359023))) (node (node (lf 55528894341157) (lf 8264916051025648255006) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144030826654) (lf 16107044936) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798663) (lf 9395634188) (lf 7986798663) (lf 7986798663)) (node (lf 3195245) (lf 8781713142954398154832) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 7822284265248361283614) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1614019) (lf 16107044942) (lf 1614019) (lf 1614019)) (node (lf 131957033582820) (lf 107761669537806) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 24740957921293) (lf 1080980466318344259) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780147877691534) (lf 123151745351720) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523155985) (lf 16845537300) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986913395) (lf 108862791794726) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 123154966773776) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 819750794927980590) (lf 31339772698647) (lf 31339772698647)) (node (lf 794711) (lf 891802896575283236) (lf 794711) (lf 794711)) (node (lf 3514795) (lf 1062939679261065252) (lf 3514795) (lf 3514795))) (node (node (lf 12416393367) (lf 8264961085922410414108) (lf 12416393367) (lf 12416393367)) (node (lf 1548443) (lf 8265096208204882935862) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 140750642962500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 7674737348549831868472) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 85767007789084) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 10603839518) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 1130494775330652172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057873069) (lf 1071934784022118414) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774698310208405636) (lf 711647908646338576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 7084333445201925619756) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353681) (lf 16845553686) (lf 132506252353681) (lf 132506252353681)) (node (lf 134706416484532) (lf 107764488110136) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 117110136283283) (lf 8264952076524132401176) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 954858784151945262) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 9003056033251550101540) (lf 3391773) (lf 3391773))) (node (node (lf 846763051944411276) (lf 963856087936253980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 12885524544) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 1130533262801600592) (lf 7852597349) (lf 7852597349)) (node (lf 3457357) (lf 9076689904751377694788) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764852231) (lf 878297596391964716) (lf 4764852231) (lf 4764852231)) (node (lf 59926403915789) (lf 954857684640038952) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 1098963530625744908) (lf 7047028805) (lf 7047028805)) (node (lf 1080995317913796782) (lf 7231952420594004721684) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 96216999387271) (lf 7084324422609508073488) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 7852433429) (lf 11141341222) (lf 7852433429) (lf 7852433429)) (node (lf 974953) (lf 114362497499206) (lf 974953) (lf 974953))) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 864790089602433076) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 138001997414448) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 936849882931986480) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140077751713934) (lf 954849988058611742) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 117653516173384) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1130537662727225452) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 8781695123058330501190) (lf 3318163) (lf 3318163)))) (node (node (node (lf 83572548485252) (lf 10939367496) (lf 83572548485252) (lf 83572548485252)) (node (lf 1062952877763625100) (lf 954862082686615592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827885064449117683724) (lf 891797947900542990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510795824) (lf 1098960780235505686) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1225023080250851340) (lf 8264952072126085890064) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93091568025198314593222676) (lf 11543347244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667543) (lf 16846258284) (lf 7986667543) (lf 7986667543)) (node (lf 17248944352) (lf 134156257230956) (lf 17248944352) (lf 17248944352))) (node (node (lf 118209782161559) (lf 1080949679992406044) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 8265096207105371308084) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054815) (lf 1130533261190987832) (lf 6376054815) (lf 6376054815)) (node (lf 3277107) (lf 1071971067906097200) (lf 3277107) (lf 3277107))) (node (node (lf 88255274414894044026257412) (lf 783713201815928862) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 639052) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863)) (node (lf 3244399) (lf 9003074085033454960744) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 105563719991326) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 131955623329876) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449976939) (lf 135249460641806) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 15033172035) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 131948912148520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 137998641790996) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496403) (lf 864774695634141208) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 7822284274044454305838) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794709) (lf 1062939682415673380) (lf 794709) (lf 794709)) (node (lf 3195149) (lf 8560118002699601379364) (lf 3195149) (lf 3195149))) (node (node (lf 253979) (lf 8265006121918684200988) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 117659958689846) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 1044943975603830854) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 8781587028970692018232) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1220741) (lf 774708756708950046) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 8265105202209998159902) (lf 11611234443) (lf 11611234443)) (node (lf 117661100425350) (lf 882790748511567884) (lf 117661100425350) (lf 117661100425350)) (node (lf 1080994218402152620) (lf 8560181040999756775438) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171471) (lf 711647911062257680) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 8264925065921484406828) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430928) (lf 882790749182656534) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986896983) (lf 129754720993336) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516071190661) (lf 105563317338136) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 11677581358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 1130531060959739942) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 936839987327270950) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 8855392004271011168284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499765) (lf 12885540928) (lf 499765) (lf 499765)) (node (lf 7315693637) (lf 1107999867945271376) (lf 7315693637) (lf 7315693637)) (node (lf 3408207) (lf 8707908145663846449220) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1171591) (lf 107213927055404) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 11543085096) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99740291179273090748661770) (lf 140754333827084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 90170020102166) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 7822194185559232315408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 8855301941074556616748) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319253) (lf 2056240) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852597305) (lf 135253218738246) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836371475) (lf 6346391615862070296604) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543157) (lf 105565196386356) (lf 4362543157) (lf 4362543157)) (node (lf 761941) (lf 129752774836272) (lf 761941) (lf 761941)) (node (lf 3326247) (lf 1098979471933243440) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 10603528222) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 1008922871206674504) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 140754334629998) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 1153052359779008582) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10201727110) (lf 13086867528) (lf 10201727110) (lf 10201727110)) (node (lf 61026184060967) (lf 100060793061416) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523139599) (lf 1130531059349127182) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192107217) (lf 91270471270436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956877) (lf 7822284257551779889168) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 11543363628) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 16509747227) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303352131776) (lf 17181818990) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615985488007) (lf 7895981168451274506268) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897432) (lf 8855446060660679245876) (lf 105565532897432) (lf 105565532897432)) (node (lf 14967038111) (lf 891820488761327684) (lf 14967038111) (lf 14967038111)) (node (lf 3424565) (lf 1099005860212703280) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682631049378) (lf 95668115193886) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744825) (lf 1008923970718318668) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 7305649320498383061004) (lf 16040911015) (lf 16040911015)) (node (lf 3408241) (lf 1153055660595642472) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335431) (lf 79169669586960) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 10603790366) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 131956428636256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 6789140487533087719438) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 83572547584016) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365777) (lf 1008922871206674472) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388905489) (lf 1130512368053829652) (lf 44535388905489) (lf 44535388905489)) (node (lf 958579) (lf 13288128560) (lf 958579) (lf 958579))) (node (node (lf 46732801155093) (lf 10200875032) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 105564793733166) (lf 101717107957911) (lf 101717107957911)) (node (lf 794649) (lf 1130537657895387172) (lf 794649) (lf 794649)) (node (lf 3244303) (lf 8560172045895129923620) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 963856087936204828) (lf 1269907) (lf 1269907)) (node (lf 2056371) (lf 954868679756546112) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 1071965573368102982) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 9076843020541638803512) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 107213926793256) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 131951999451166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 936833944040112140) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 9932505108) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 783705503087001616) (lf 25840603750411) (lf 25840603750411)) (node (lf 62125695639569) (lf 810742496027377708) (lf 62125695639569) (lf 62125695639569)) (node (lf 102158438002440724053245970) (lf 1044920335768289302) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805189939383) (lf 108864805060676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117108525670533) (lf 1080947480969445400) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 116559910174766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 1130534359494672422) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 8560118003799113007142) (lf 3473695) (lf 3473695))) (node (node (lf 10551960965571011592206) (lf 8855446047466539712540) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 8265105220901695832128) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 1062977065811017832) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 1153052359644790852) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 1080971124496269356) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 95662746484776) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 738675560569667598) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856913489) (lf 107762206408726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783713206245908614) (lf 7084333429808762830864) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 29140480991253) (lf 1008900880974020652) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 16845930564) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056435) (lf 130855843250256) (lf 2056435) (lf 2056435))) (node (node (lf 87421443301523) (lf 711654508266242076) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953443865) (lf 12080185396) (lf 35737953443865) (lf 35737953443865)) (node (lf 761885) (lf 138005084799024) (lf 761885) (lf 761885)) (node (lf 3326251) (lf 1044942872669356080) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 774706002426953758) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 1080981565829988424) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 78074720927756) (lf 7047274535) (lf 7047274535)) (node (lf 3309923) (lf 8707908152260916215888) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2885787659) (lf 1597512) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 105558351282216) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 1071941932995690510) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419347177) (lf 108862657576996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114358941237388) (lf 79170072281104) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322458773) (lf 8855401020266358947884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 2097403) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 747687701318516772) (lf 3260675) (lf 3260675))) (node (node (lf 6715326495144419672198) (lf 8264925057125391384604) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 105565330604086) (lf 516147) (lf 516147)) (node (lf 141302345474257) (lf 1044942876092203076) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359035) (lf 140753326932016) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 7822230222052832739358) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 15033172044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 1107962482066325516) (lf 1908841) (lf 1908841)) (node (lf 3408249) (lf 1153056760912593012) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 100066161770526) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 1080981565829988430) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 91268994875406) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 131954482479182) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 5235081256) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523156041) (lf 140747018035214) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153054011731837136) (lf 135250937036836) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3422740499) (lf 8265096187314162008080) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 7896017207143898185774) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712789) (lf 1130504672546062372) (lf 712789) (lf 712789)) (node (lf 3416479) (lf 828752495148138532) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 8264952078723155656732) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 963870381587415094) (lf 1564861) (lf 1564861)) (node (lf 140752589652176) (lf 1130534361507938372) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408193) (lf 7674728341350577111096) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 83567716098072) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 954849988058923038) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276495052932) (lf 738675560435449868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722466349) (lf 1153012773601722382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 702640711941718032) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 1080987063388209192) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192721) (lf 1130534358286712852) (lf 62128917192721) (lf 62128917192721)) (node (lf 134705544077493) (lf 16375513136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108257235091) (lf 8264925054926368129048) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 963865983540887598) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 882796796832153638) (lf 761883) (lf 761883)) (node (lf 3293461) (lf 9076689887159191650340) (lf 3293461) (lf 3293461))) (node (node (lf 10478164998020038606860) (lf 1080949679992700956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 954868679756578880) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1044949473161969744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244363) (lf 1153056756886061112) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 13086851112) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 94562832187432) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 1130533258238197772) (lf 7047028807) (lf 7047028807)) (node (lf 132507192058031) (lf 134150351650836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365067) (lf 9664004112) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 8855247897879028072492) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1107970730551590934) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 134153572876356) (lf 7986913385) (lf 7986913385))) (node (node (lf 7822230218758660702340) (lf 8855392002071987912728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655861) (lf 131953073193006) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 107762541953072) (lf 1663131) (lf 1663131)) (node (lf 3227941) (lf 8781587019075087368230) (lf 3227941) (lf 3227941))) (node (node (lf 999886538786652302) (lf 864777994169024542) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 5235114056) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 140754334580840) (lf 16443613413) (lf 16443613413)) (node (lf 3473755) (lf 9076734941847163109446) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13356032135) (lf 107215269232704) (lf 13356032135) (lf 13356032135)) (node (lf 1062944631225090188) (lf 864790088797028392) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1130504671069667342) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722499121) (lf 8707601875600417259542) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398543) (lf 8855220860888101011472) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 963864884029259820) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 15570526312) (lf 1761367) (lf 1761367)) (node (lf 208914457788476) (lf 134155988795496) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 118208171548823) (lf 85766739132444) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 963869282075787316) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338127) (lf 936849887965347896) (lf 6510338127) (lf 6510338127)) (node (lf 3506479) (lf 1098987168514752560) (lf 3506479) (lf 3506479))) (node (node (lf 88255274414894044227608610) (lf 94568603549726) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 117653516173388) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 107761535320076) (lf 6912794663) (lf 6912794663)) (node (lf 3244397) (lf 1153051260938453072) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 7896071241543333707806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630403) (lf 8265105231896812109908) (lf 1630403) (lf 1630403)) (node (lf 15638249700) (lf 114358739402766) (lf 15638249700) (lf 15638249700))) (node (node (lf 42333143965709) (lf 14227767363) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260774) (lf 131948912115752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750412361) (lf 738675560972320788) (lf 53331750412361) (lf 53331750412361)) (node (lf 7718199347) (lf 114360350015526) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 7896026214343152943150) (lf 65424767508519) (lf 65424767508519)) (node (lf 712777) (lf 1130512369127571492) (lf 712777) (lf 712777)) (node (lf 3547567) (lf 1071946878650023972) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 100066027552796) (lf 12416393365) (lf 12416393365)) (node (lf 2056381) (lf 116560447045686) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 140754334285892) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 963856087936163868) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 8265096195010743402526) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 85221546786828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823917) (lf 140747018207246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 774704907479523466) (lf 6346391609265000529936) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055115281) (lf 783720897994670124) (lf 26941055115281) (lf 26941055115281)) (node (lf 16107962577) (lf 738675561106538518) (lf 16107962577) (lf 16107962577)) (node (lf 1103514964915290292) (lf 108863999754296) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86321931657349) (lf 8855247886883911794712) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505322663) (lf 963865983540903982) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 936839992360697894) (lf 1810643) (lf 1810643)) (node (lf 3440925) (lf 9003074047650059616292) (lf 3440925) (lf 3440925))) (node (node (lf 990878240020267148) (lf 1008892084881047580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532541) (lf 963875879145553984) (lf 532541) (lf 532541)) (node (lf 7047258181) (lf 1130534362313244752) (lf 7047258181) (lf 7047258181)) (node (lf 3490125) (lf 9002947964452679057476) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617434119) (lf 94568939323436) (lf 2617434119) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 963864884028997672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047094345) (lf 1130537656284774412) (lf 7047094345) (lf 7047094345)) (node (lf 131957436268718) (lf 7305739396888977145876) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 96217938927759) (lf 774698305577123856) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 864785691287486508) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 16845684774) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986815033) (lf 127556637229126) (lf 7986815033) (lf 7986815033))) (node (node (lf 30238650343447) (lf 8855446045267516456984) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655849) (lf 864790089736650804) (lf 3825655849) (lf 3825655849)) (node (lf 794717) (lf 138002668585008) (lf 794717) (lf 794717)) (node (lf 3211559) (lf 1044936275599491120) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 963857187447570462) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 131948912164936) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 140754334613612) (lf 16443547813) (lf 16443547813)) (node (lf 3375457) (lf 9076843028238220197958) (lf 3375457) (lf 3375457)))) (node (node (node (lf 83572548485252) (lf 13086851144) (lf 83572548485252) (lf 83572548485252)) (node (lf 1433647) (lf 1008905279020367912) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1130512367651176462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312604388730732592) (lf 8560181045397803286550) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389090457605750796) (lf 98965710602256) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973740197) (lf 963864884029276204) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 15973179502) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248944320) (lf 135255768875116) (lf 17248944320) (lf 17248944320))) (node (node (lf 100615985488019) (lf 10469310492) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 116560312827956) (lf 105565532897460) (lf 105565532897460)) (node (lf 6375989279) (lf 1130534360702631992) (lf 6375989279) (lf 6375989279)) (node (lf 3309875) (lf 140751447654448) (lf 3309875) (lf 3309875))) (node (node (lf 99517413499013) (lf 7822203200455068467230) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 963886874261880908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 9076870068527682142312) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 116561319460899) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 86866519457822) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943860034904130) (lf 8855446079352376918102) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315742763) (lf 17181032462) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000833945388945089052676) (lf 16107044931) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 622632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 1130504671472320532) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 17181229094) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 83567715876888) (lf 15944596496389) (lf 15944596496389)) (node (lf 93696104730989123407855654) (lf 7896071250339426730030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696393) (lf 1130533259848810532) (lf 696393) (lf 696393)) (node (lf 3244301) (lf 8707691955289546227748) (lf 3244301) (lf 3244301))) (node (node (lf 221195) (lf 105563585773596) (lf 221195) (lf 221195)) (node (lf 2056383) (lf 123157516910646) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 1130531063107223622) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 8707908139066776682552) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1351813) (lf 878296495940796446) (lf 1351813) (lf 1351813)) (node (lf 15772000427) (lf 8855401012569777553438) (lf 15772000427) (lf 15772000427)) (node (lf 126457193447558) (lf 1130511268005314572) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957302050988) (lf 8560226076996030562318) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 25840603766799) (lf 7822131135164449013776) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695672337) (lf 8855220876281263800364) (lf 62125695672337) (lf 62125695672337)) (node (lf 131956429430928) (lf 1130511268676403222) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986667575) (lf 134152767569976) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 1008889885857742872) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 7896161322331974303790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1062940781927301158) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 1044926379994775590) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 7896161332227578953792) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 1130538760359821392) (lf 7315693605) (lf 7315693605)) (node (lf 3457359) (lf 9076843027138708570180) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1237127) (lf 94568939372588) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 864786790262095912) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 698140415144149006) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946281) (lf 91269531746326) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 711647915559436422) (lf 8855211853688846254096) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 105564659515436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 12349300792) (lf 121510330671253) (lf 121510330671253)) (node (lf 958521) (lf 17181491270) (lf 958521) (lf 958521))) (node (node (lf 47830836371463) (lf 6641539521041959993372) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339638497305) (lf 954862082686779444) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241820701) (lf 138004547862576) (lf 6241820701) (lf 6241820701)) (node (lf 3375401) (lf 1107986671322202160) (lf 3375401) (lf 3375401))) (node (node (lf 1351843) (lf 6420241643651337650206) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 1080980466318344264) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 1108019656671526939) (lf 7449944167) (lf 7449944167)) (node (lf 3514795) (lf 9076897071433748742214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10201727108) (lf 131952334995528) (lf 10201727108) (lf 10201727108)) (node (lf 61026184060943) (lf 1008906378532012072) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806791) (lf 1062927584632987662) (lf 61028331806791) (lf 61028331806791)) (node (lf 141303419363561) (lf 11006246948) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114908697059469) (lf 8855301925681393827856) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025317) (lf 8265096202707324796972) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 16510050422) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 135256305746036) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 94568469331996) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532881048) (lf 123157382692916) (lf 105565532881048) (lf 105565532881048)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 1108013059601662000) (lf 3506485) (lf 3506485))) (node (node (lf 1026915284114751620) (lf 810734799177547806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728441) (lf 1080981565829988428) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 828739301008605196) (lf 16577781959) (lf 16577781959)) (node (lf 3457393) (lf 1153056760107286632) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597575) (lf 107212048007184) (lf 1597575) (lf 1597575)) (node (lf 57728185999399) (lf 954849988058906654) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 698136016963354636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584194667) (lf 7231862345302922264590) (lf 7584194667) (lf 7584194667))) (node (node (lf 95118293049483) (lf 5829873768000938803216) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695688749) (lf 14227767336) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 936833944576983060) (lf 53331750395921) (lf 53331750395921)) (node (lf 958549) (lf 13959299120) (lf 958549) (lf 958549))) (node (node (lf 46732801187861) (lf 774702703892070424) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 95662612480046) (lf 135802102669491) (lf 135802102669491)) (node (lf 598041) (lf 1130538757407031332) (lf 598041) (lf 598041)) (node (lf 3375377) (lf 9002893903664964468772) (lf 3375377) (lf 3375377))) (node (node (lf 1269899) (lf 1080949679992668188) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 963875879145504832) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 1130534361642156102) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 1153049060304551992) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 95668450738216) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 783720896249823272) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 1130517865075179532) (lf 4899528773) (lf 4899528773)) (node (lf 62129856700463) (lf 101165002326036) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789794827) (lf 819734300642836496) (lf 43432789794827) (lf 43432789794827)) (node (lf 62126769446929) (lf 810742496161595436) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 1130531059885998102) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 114362363281476) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117110136348821) (lf 10201169944) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 8265105211006091182126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1130537658029604902) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613777399830) (lf 123155772080156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 8855401031261475225664) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 1130533264412213352) (lf 15906709733) (lf 15906709733)) (node (lf 3277139) (lf 1153055658179723332) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 95668450951214) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 963865983540641832) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 747682759824424974) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913457) (lf 108861718052886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 783713206178758790) (lf 783705504831881232) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412501) (lf 1080958476085690412) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 13288824902) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056427) (lf 134154378182736) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834835) (lf 7895918118056491204636) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543145) (lf 954862082686812212) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 138005219033136) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 1098986069003108400) (lf 3457325) (lf 3457325))) (node (node (lf 1351717) (lf 774706002561171486) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 14362001480) (lf 12819292335) (lf 12819292335)) (node (lf 7986864231) (lf 6051171644292049518604) (lf 7986864231) (lf 7986864231)) (node (lf 3178857) (lf 8781695128555888640080) (lf 3178857) (lf 3178857)))) (node (node (node (lf 9597722763) (lf 13086867532) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 963875879145439272) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 1130534357884059662) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057856721) (lf 114360215797796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 9664266256) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 747687708499165220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 6789149506826970382372) (lf 3293443) (lf 3293443))) (node (node (lf 7895918115861830975622) (lf 95667980976156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516139) (lf 963870381587365942) (lf 516139) (lf 516139)) (node (lf 123709958095056) (lf 1130531062973005892) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391803) (lf 140753461166128) (lf 3391803) (lf 3391803))) (node (node (lf 88859811084653856798556166) (lf 8264952079822667284510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922748) (lf 16107044940) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584161865) (lf 8707754992490189996044) (lf 7584161865) (lf 7584161865)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 127005338427527) (lf 864777994974527518) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 14362001486) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 9529851918) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7453250302387237781643) (lf 639043) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 116553870278696) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412365) (lf 140754333843470) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153054011731804368) (lf 11140464678) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10134659219) (lf 116557896908816) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8264952088618760306734) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167513) (lf 882795697320525860) (lf 5839167513) (lf 5839167513)) (node (lf 3449251) (lf 891802890870849572) (lf 3449251) (lf 3449251))) (node (node (lf 1677910037) (lf 8855247889082935050268) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 1008906378532208694) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 9076680890955053170744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 10201096216) (lf 2483134469) (lf 2483134469)) (node (lf 10920940896786848227366) (lf 963857187447881758) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1630279) (lf 1130493675819008012) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 828740400520232974) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 8264843985735028801552) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446959) (lf 15033172008) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 1130537656821645332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 134706416615636) (lf 16509747248) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 99516339626131) (lf 95667712540696) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669463) (lf 1008901980485681198) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 1130511269750145062) (lf 778315) (lf 778315)) (node (lf 3162391) (lf 8707908128071660404772) (lf 3162391) (lf 3162391))) (node (node (lf 85837127663780156267462668) (lf 10469605404) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 963875879145537600) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1130531063778312272) (lf 1876069) (lf 1876069)) (node (lf 3375437) (lf 8707755023276515573828) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543626759) (lf 1335336) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 94563100622888) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416069) (lf 1071941932861472780) (lf 5436416069) (lf 5436416069)) (node (lf 131957436268774) (lf 135249863294996) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 96216999387275) (lf 6420241635954756255760) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691421747) (lf 98967589650476) (lf 3691421747) (lf 3691421747)) (node (lf 7852433477) (lf 11007123492) (lf 7852433477) (lf 7852433477)) (node (lf 974965) (lf 135253084520516) (lf 974965) (lf 974965))) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558569) (lf 7896026217641687826484) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956932425629850) (lf 138001863180336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309861) (lf 9003056034351061729318) (lf 3309861) (lf 3309861))) (node (node (lf 999903581552459926) (lf 86866250760222) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 131948912148552) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906676933) (lf 1071986464089030764) (lf 15906676933) (lf 15906676933)) (node (lf 3490139) (lf 1153035867104346182) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10268844167) (lf 1008913531800387648) (lf 10268844167) (lf 10268844167)) (node (lf 1062952877763674252) (lf 98960878764072) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 882790748645785614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 9002749780780306956310) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398541) (lf 95667175669776) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025198314593337380) (lf 1008900880974053420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986667591) (lf 16846225512) (lf 7986667591) (lf 7986667591)) (node (lf 1711431637323710524) (lf 135255500439656) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 100615582834823) (lf 954848888546983964) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 1008905279020580916) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338079) (lf 1130517868027969592) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 1044949469739221040) (lf 3211569) (lf 3211569))) (node (node (lf 88255274378863047984037892) (lf 6715398556030482104350) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208975238779568176) (lf 123151745400908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 108861046964236) (lf 16040927463) (lf 16040927463)) (node (lf 3309933) (lf 1153052360450097232) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 8265006123018195828766) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663171) (lf 117661971955796) (lf 1663171) (lf 1663171)) (node (lf 16108036326) (lf 127552879132686) (lf 16108036326) (lf 16108036326))) (node (node (lf 42334217707533) (lf 14362001475) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071952929991475342) (lf 589864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434569) (lf 1130493676355878932) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 8264961095818015064110) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839069209) (lf 1044925283906158628) (lf 5839069209) (lf 5839069209)) (node (lf 3383707) (lf 1098968476816900132) (lf 3383707) (lf 3383707))) (node (node (lf 101165338640532) (lf 864776895597117468) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 8265105215404137693238) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 936857584546742342) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 1153030368606601272) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 1080949679992627228) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 8855392005370522796062) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 137998104920076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131957302051044) (lf 1153022669206519822) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 774704907278172292) (lf 6420178585559972954128) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695672361) (lf 783720898397323308) (lf 62125695672361) (lf 62125695672361)) (node (lf 15034097808) (lf 747682760361295894) (lf 15034097808) (lf 15034097808)) (node (lf 134705476960436) (lf 114361557975096) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 99516339658901) (lf 98966247473176) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322647) (lf 1008901980485697582) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810635) (lf 1130517866820010022) (lf 1810635) (lf 1810635)) (node (lf 3473693) (lf 1153055656032239652) (lf 3473693) (lf 3473693))) (node (node (lf 990895282651873428) (lf 1080949679992717340) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 1008911876090347584) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 1098992668690514000) (lf 7047258149) (lf 7047258149)) (node (lf 3539277) (lf 9076734940747651481668) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4764917767) (lf 107213927022636) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 1008900880973791272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 1130538755796418572) (lf 1663051) (lf 1663051)) (node (lf 131957436235950) (lf 8560117993903508357140) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 96217938911371) (lf 774698305845559312) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 7896071249239915102252) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 393243) (lf 134704470319301) (lf 134704470319301)) (node (lf 974905) (lf 129755660517446) (lf 974905) (lf 974905))) (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542185) (lf 7822284277342989189172) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 127553751547952) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 1062950674377408560) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 1008893184392364062) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 639048) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 1130537662861443182) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 1153049061244076102) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9664774276) (lf 10939383880) (lf 9664774276) (lf 9664774276)) (node (lf 26941189349415) (lf 12080021544) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 1130517865209397262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192107241) (lf 9076843001849941131286) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023082331250702) (lf 100065222246416) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 99517816152213) (lf 1008900880974069804) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164759) (lf 16846274670) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248813248) (lf 17181802604) (lf 17248813248) (lf 17248813248))) (node (node (lf 118208171532435) (lf 7084324429206577840156) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 8265105214304626065460) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101321431) (lf 1130537659237564472) (lf 15101321431) (lf 15101321431)) (node (lf 3375413) (lf 1062977062656868400) (lf 3375413) (lf 3375413))) (node (node (lf 125906229502117) (lf 7895990176750040891422) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 1008922871206674508) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577847527) (lf 135249326424076) (lf 16577847527) (lf 16577847527)) (node (lf 3309935) (lf 1153052362060709992) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138823) (lf 684626312694005776) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 86866653675550) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 123159664394326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040960235) (lf 6125057700878335901710) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017446539126980612) (lf 6420151563962208682000) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 123151745400872) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 1130511268542185492) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 12348489776) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 1008889885857480728) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696345) (lf 1071946881670430756) (lf 696345) (lf 696345)) (node (lf 3293453) (lf 9002839860469435924516) (lf 3293453) (lf 3293453))) (node (node (lf 1286299) (lf 85767007830044) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 131953610063926) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1062958374113345606) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 8781695115361749106744) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1613957) (lf 10603749406) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 117658348077086) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 891797947766325260) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307833233580) (lf 8781587005880947834894) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 43432789811215) (lf 86871082516496) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416572945) (lf 95669054717996) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 891797948437413910) (lf 1728595) (lf 1728595)) (node (lf 65427854778423) (lf 135252279214136) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 117110136316053) (lf 1080947480969412632) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 8265096203806836424750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1130533259983028262) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 1098969576328527910) (lf 3408159) (lf 3408159))) (node (node (lf 34636696838159) (lf 8265105201110486532124) (lf 34636696838159) (lf 34636696838159)) (node (lf 499757) (lf 8265096213702441074752) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 140751448268880) (lf 7852564549) (lf 7852564549)) (node (lf 3178833) (lf 1153049061109858372) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 107213927071788) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 95662343831592) (lf 130303739125925) (lf 130303739125925)) (node (lf 128656485138570) (lf 10403037198) (lf 128656485138570) (lf 128656485138570)) (node (lf 62129856946257) (lf 10066722838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 783705509597364358) (lf 94567664025616) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 94563100852268) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 16845832248) (lf 134704470204565) (lf 134704470204565)) (node (lf 860217) (lf 127557308317776) (lf 860217) (lf 860217))) (node (node (lf 47832447049751) (lf 711654507863588892) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639465) (lf 963869282075738164) (lf 3825639465) (lf 3825639465)) (node (lf 761933) (lf 130852286480432) (lf 761933) (lf 761933)) (node (lf 3457321) (lf 140749836845104) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 6641602572536254922782) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 14227767368) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 1130538762775740532) (lf 7986815079) (lf 7986815079)) (node (lf 3539297) (lf 1153055658313941062) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 131948912115779) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 12214255656) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 1062934733740933134) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074449) (lf 101166076067876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 105562780467216) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 116559775957036) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 16846340214) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 17181868148) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 6715398554930970476572) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 131953475846196) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 936856485035114564) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359031) (lf 140753058463792) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682161262724) (lf 810734799445983262) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304824) (lf 14362001484) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 891789696731316236) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 1153052362329145452) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 963849490866397200) (lf 1204363) (lf 1204363)) (node (lf 31339370061861) (lf 963857187447865374) (lf 31339370061861) (lf 31339370061861)) (node (lf 125358554259650) (lf 698139315498287116) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742797) (lf 7305649321597894688782) (lf 7315742797) (lf 7315742797))) (node (node (lf 86321394720901) (lf 6420169578360718196752) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416622121) (lf 1008923970718318632) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418129) (lf 1130517865612050452) (lf 62127843418129) (lf 62127843418129)) (node (lf 958517) (lf 15570108464) (lf 958517) (lf 958517))) (node (node (lf 83418980840614172431630340) (lf 8264916047727113371672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 95662746697774) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691792315561036808216) (lf 91269867372582) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3408145) (lf 8560181053094384680996) (lf 3408145) (lf 3408145))) (node (node (lf 33537050976269) (lf 10469572636) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056363) (lf 1008911876090298432) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 1107994370387132486) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 9003083065844430651448) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 10939334696) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 810742494416699432) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 1044920335097200652) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076637231) (lf 107762072190996) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 43433863667727) (lf 864770297587630096) (lf 43433863667727) (lf 43433863667727)) (node (lf 91882494649641645491191848) (lf 7822230229749414133804) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916691) (lf 1071941933532561430) (lf 14295916691) (lf 14295916691)) (node (lf 135805928259766) (lf 127556503011396) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6641530511650192507012) (lf 10201186328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1130538757541249062) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 9076626837863919976486) (lf 3522847) (lf 3522847))) (node (node (lf 10551960982613777399822) (lf 131951865233436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 117660629778496) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 1130534363923857512) (lf 16443580645) (lf 16443580645)) (node (lf 3211609) (lf 1153056757691367492) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 107214061273134) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 1008901980485435432) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1130494775464869902) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 127553416003606) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 783705505100316688) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 11543314476) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 16845946950) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 208914994790492) (lf 135253889826896) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 118207768879251) (lf 8264852999531353325596) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 963869282075770932) (lf 4362543129) (lf 4362543129)) (node (lf 15101304989) (lf 17181925424) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 140750642249776) (lf 3506477) (lf 3506477))) (node (node (lf 29140078370853) (lf 7822194193255813709854) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 1080987063388209224) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 81373255860236) (lf 7449927751) (lf 7449927751)) (node (lf 3211625) (lf 9076843033735778336848) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11476770955) (lf 131954482479180) (lf 11476770955) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 1008911876090232872) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100948774286038799349235726) (lf 1130537656418992142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419347153) (lf 127554355527716) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1543675923) (lf 1008885487811264528) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 8855446056262632734764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1130494776941264932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 7896026205551489900690) (lf 7084360458003596869660) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 12214403126) (lf 417835) (lf 417835)) (node (lf 140752589668572) (lf 1062957274601717828) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506491) (lf 140753863868464) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 98966650126366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441922744) (lf 1080980466318344270) (lf 140750441922744) (lf 140750441922744)) (node (lf 7584161833) (lf 8707800028486463782924) (lf 7584161833) (lf 7584161833)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 819750800901554310) (lf 864777995108745246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 15033172046) (lf 680003) (lf 680003)) (node (lf 131957033582820) (lf 101164599672846) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1155085) (lf 1597518) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 117653516124200) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 698140415546802196) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011597586640) (lf 101166210285606) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013707411) (lf 117657408552976) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 98967723868206) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 891802890870751259) (lf 6510272585) (lf 6510272585)) (node (lf 3482023) (lf 1044925280483147812) (lf 3482023) (lf 3482023))) (node (node (lf 10268893333) (lf 98966515908636) (lf 10268893333) (lf 10268893333)) (node (lf 1548459) (lf 7896161326730020814902) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 1130538759554515012) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 1153029269094957112) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 878296495806578716) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848227364) (lf 1008893184392675358) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 47834058006599) (lf 747682759690207244) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016382146554406048989228) (lf 936826793187737614) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 702640716170477700) (lf 85771570872336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688721) (lf 16107044904) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461164236816) (lf 10403102742) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 134706416615604) (lf 2097200) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 117108525670547) (lf 7084360455804573614104) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 11677564974) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955020955674) (lf 891803996086911014) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375389) (lf 8781695104366632828964) (lf 3375389) (lf 3375389))) (node (node (lf 103914386137229) (lf 954848888547295260) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 1008911876090331200) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 1062963871671484496) (lf 7315726437) (lf 7315726437)) (node (lf 3391821) (lf 9002902928456405270596) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 783720904101576748) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 94563234840616) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 1130534357749841932) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080995317913796782) (lf 7305649324896429572116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87420906365063) (lf 6641602564839673528336) (lf 87420906365063) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 8264961094718503436332) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5704818709) (lf 16845668388) (lf 5704818709) (lf 5704818709)) (node (lf 7986913337) (lf 17181474884) (lf 7986913337) (lf 7986913337))) (node (node (lf 7822230220957885309060) (lf 8855401009271242670104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 8264961099116549947444) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 108862053597232) (lf 1810525) (lf 1810525)) (node (lf 3326245) (lf 1153052357631524902) (lf 3326245) (lf 3326245))) (node (node (lf 999903581552459918) (lf 86866653413406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 622664) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1130534364192292972) (lf 15906676901) (lf 15906676901)) (node (lf 3539291) (lf 8707908146763358076998) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10268844165) (lf 12885450816) (lf 10268844165) (lf 10268844165)) (node (lf 8707709974640019669132) (lf 98961147199528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 1130511268139532302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488510992464) (lf 9076545764274534137878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1225005488064806924) (lf 7084360451406527102992) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93091568025198314593337364) (lf 1080958476085723180) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839052823) (lf 15838961772) (lf 5839052823) (lf 5839052823)) (node (lf 141303419248833) (lf 17181769832) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118207768879239) (lf 1008892084880736284) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 12080234548) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054863) (lf 1130531062167699512) (lf 6376054863) (lf 6376054863)) (node (lf 3244337) (lf 1062963868517138480) (lf 3244337) (lf 3244337))) (node (node (lf 88255274414891845003001860) (lf 7084333437505344225310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806208975238779568176) (lf 131948912164940) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577798375) (lf 114358605185036) (lf 16577798375) (lf 16577798375)) (node (lf 3342701) (lf 8781713156148537688168) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8855301933377975222302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 16108036324) (lf 130851414065166) (lf 16108036324) (lf 16108036324))) (node (node (lf 42333143932933) (lf 15033172003) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260750) (lf 123151745384488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523123217) (lf 747682760227078164) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662547) (lf 130853024677926) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 810731499300388888) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 712729) (lf 1130531060825522212) (lf 712729) (lf 712729)) (node (lf 3178765) (lf 7305739405685070168100) (lf 3178765) (lf 3178765))) (node (node (lf 237595) (lf 7896071240443822080028) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 8855401025763917086774) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 1130517868967493702) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 8560226100085774745656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155205) (lf 10469531676) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 116558836432926) (lf 11745468587) (lf 11745468587)) (node (lf 126458200121538) (lf 1130504670935449612) (lf 126458200121538) (lf 126458200121538)) (node (lf 1080994218402152620) (lf 7674737325460087685134) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 774704907479523460) (lf 7084261372214724771856) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416605713) (lf 7895990184446622285868) (lf 35737416605713) (lf 35737416605713)) (node (lf 16107839632) (lf 85222217875478) (lf 16107839632) (lf 16107839632)) (node (lf 2023543) (lf 127555697705016) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 8265006119719660945432) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 1080959575597367342) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1044926383417786406) (lf 2056413) (lf 2056413)) (node (lf 3490077) (lf 828753594659766310) (lf 3490077) (lf 3490077))) (node (node (lf 990895282651873420) (lf 10469621788) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 1080969471202017344) (lf 4094074909) (lf 4094074909)) (node (lf 7852630117) (lf 1130537660848177232) (lf 7852630117) (lf 7852630117)) (node (lf 3359055) (lf 1153035866970128452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 94568939356204) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 1080958476085461032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 140747891376140) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877742) (lf 1153055654958497812) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911367) (lf 774698305979777040) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 8265006130714777223212) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1269808) (lf 117112149942421) (lf 117112149942421)) (node (lf 958569) (lf 130855172161606) (lf 958569) (lf 958569))) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 8265006135112823734324) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 138004279394352) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1071957873766367280) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 1080950779504033822) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 963886874261880904) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 1130538762373087342) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473761) (lf 8781713137456840015942) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10201645188) (lf 5235081283) (lf 10201645188) (lf 10201645188)) (node (lf 26941189316623) (lf 100060390408232) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114897932) (lf 1044920335231418382) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419363565) (lf 9076897045045469675542) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1225023082331250700) (lf 864770298527350800) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 103916265447589) (lf 1080958476085739564) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 16846323828) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303352131776) (lf 135255903092846) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782145171) (lf 774704902915325980) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857240) (lf 117659824472116) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101321375) (lf 1130538758749208632) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 1071984262045827120) (lf 3391797) (lf 3391797))) (node (node (lf 810742502000967812) (lf 8264925058224903012382) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187618913452080) (lf 14227767372) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040911047) (lf 738667307924226060) (lf 16040911047) (lf 16040911047)) (node (lf 3375473) (lf 9076897090125446414440) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204359) (lf 878296495001272336) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 963857187447832606) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681079912863791333380) (lf 131955757547606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 738668407435853838) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 684626313432203280) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622125) (lf 639016) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 891797948303196180) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 13153894448) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1080947480969150488) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 8855301942174068244526) (lf 101717107957927) (lf 101717107957927)) (node (lf 794697) (lf 1130534359360454692) (lf 794697) (lf 794697)) (node (lf 3162383) (lf 7305793448880598712356) (lf 3162383) (lf 3162383))) (node (node (lf 1302683) (lf 85767142047772) (lf 1302683) (lf 1302683)) (node (lf 1466523) (lf 105558351347776) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 9003056044246666379320) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 94568939094056) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 123155906297886) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 1130512367516958732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957302001836) (lf 1153052356020912142) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 43433863553039) (lf 774698303698042896) (lf 43433863553039) (lf 43433863553039)) (node (lf 62126769446953) (lf 7084360466799689891884) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 1130512368188047382) (lf 5839167571) (lf 5839167571)) (node (lf 135805995245751) (lf 17181376568) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626117) (lf 10201137176) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 8855392014166615818286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 1071947981182058534) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 140748628820006) (lf 3440927) (lf 3440927))) (node (node (lf 10551816850382935736334) (lf 117658213859356) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499741) (lf 116561118134336) (lf 499741) (lf 499741)) (node (lf 7852564517) (lf 140754334384208) (lf 7852564517) (lf 7852564517)) (node (lf 3211601) (lf 1153051260133146692) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 963864884029186092) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 95662612267048) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 16845488142) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946225) (lf 101165136543766) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 783713206245908618) (lf 6715398548333900709904) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638579237) (lf 963864884029227052) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 13154607172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1693418338862825528) (lf 129756331606096) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84023517546404981246148614) (lf 711654508132024348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 1080962874132201524) (lf 3825639449) (lf 3825639449)) (node (lf 6241755165) (lf 138004682096688) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 891820483057057840) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 7084324430306089467934) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 1008923970718318664) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 140754334679156) (lf 7047274567) (lf 7047274567)) (node (lf 3162467) (lf 1153056757825585222) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006739467) (lf 589891) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810447) (lf 105558217064488) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232238784527) (lf 1130533258372415502) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419363537) (lf 107763145932836) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940557) (lf 79169938063376) (lf 14026940557) (lf 14026940557)) (node (lf 134702859460757) (lf 8265105209906579554348) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 2097307) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 17181884534) (lf 3227907) (lf 3227907))) (node (node (lf 118209782145159) (lf 7895990175650529263644) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 8265006136212335362102) (lf 499755) (lf 499755)) (node (lf 141302345490641) (lf 1130517868833275972) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 1071986461069115440) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 810734799580200990) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 1080987063388209228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 936825693676109836) (lf 15503777959) (lf 15503777959)) (node (lf 3252619) (lf 1153055660864077932) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 7158066364012550996100) (lf 1080943082922860560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 1008893184392658974) (lf 57727649128485) (lf 57727649128485)) (node (lf 116561454579844) (lf 10403020812) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584194637) (lf 8560027918612425900046) (lf 7584194637) (lf 7584194637))) (node (node (lf 95117487743109) (lf 7084252365015470014480) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941189333009) (lf 1080981565829988392) (lf 26941189333009) (lf 26941189333009)) (node (lf 53331750363153) (lf 1044920335634071572) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 15838576688) (lf 7852433461) (lf 7852433461))) (node (node (lf 86321931657363) (lf 8855211858086892765208) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505339063) (lf 963865983540854830) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 137999849750566) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 8707755005684329529380) (lf 3457297) (lf 3457297))) (node (node (lf 51129237020685) (lf 963856087936237596) (lf 51129237020685) (lf 51129237020685)) (node (lf 2056347) (lf 12885491776) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 1130538759688732742) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 9076897063737167347768) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 4832387112) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 819749693805658152) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416071) (lf 1130531059214909452) (lf 5436416071) (lf 5436416071)) (node (lf 110620845065368920025317422) (lf 108861583835156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81604190059559036492267526) (lf 79169669365776) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91882494582086001678942224) (lf 7896017206044386557996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16309215443) (lf 1098963531296833558) (lf 16309215443) (lf 16309215443)) (node (lf 135805928128694) (lf 129755526299716) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7822122132367603810436) (lf 7896161310237346398232) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 8855446057362144362542) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 140754334040102) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 1153022670817132582) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572064459407374) (lf 783713199668396062) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 123158187999296) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 1130537662458789992) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 8781587036667273412678) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 107214061289518) (lf 11208417415) (lf 11208417415)) (node (lf 846771849111306380) (lf 11677319208) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 85221681004558) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 129752439291926) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854093) (lf 7822203192758487072784) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 94563235102764) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 13959913552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208914994790460) (lf 17181573200) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 87421443301511) (lf 86871887822876) (lf 87421443301511) (lf 87421443301511)) (node (lf 3825541145) (lf 1080962874132234292) (lf 3825541145) (lf 3825541145)) (node (lf 14832803997) (lf 1130511270958104632) (lf 14832803997) (lf 14832803997)) (node (lf 3522861) (lf 1044943972181000240) (lf 3522861) (lf 3522861))) (node (node (lf 29140078338053) (lf 7895981169550786134046) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 15033172040) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 90169349013516) (lf 7449927719) (lf 7449927719)) (node (lf 3178861) (lf 1153049061915164752) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13624254603) (lf 622659) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 12885426216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 1107970730014720014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 129753378816036) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 9664299024) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 123156845821996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 90170355744804) (lf 6510272597) (lf 6510272597)) (node (lf 3326211) (lf 8560036937906308562980) (lf 3326211) (lf 3326211))) (node (node (lf 7896026202252887867526) (lf 810733699665920028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 352283) (lf 1008906378532192310) (lf 352283) (lf 352283)) (node (lf 1153045214564942032) (lf 1130533261996294212) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 140753998102576) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 819741998432305182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 14227767374) (lf 140750441906360) (lf 140750441906360)) (node (lf 62129453998121) (lf 81373390077966) (lf 62129453998121) (lf 62129453998121)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p26601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a3435d50bd8bd642f289ac6510c0944ce13580daa2631674327512f84e207ea896c62f0b3a1a9227dc4010b6a131420c44f989f214cc27d512b80c6426a894c4bb09ed449e26384188e9310243a4433980a601ba19bc337071a0ce2892c02f01e21b02891c5bd0c1544860e6826f03f602fc3a687198fee1c620bcc011001a05e2217c40b085d0c1602e843286030c141c28300a23f156c88ec56d0af542060319080a237058c2b884f6a23304bc2af84da83030eac1da8ab682fb060400b817c924f074c01c81ee8d5b0d7c1ad89268d53041409e46378d5a163c35446338c6e163431951178aaa02341ff8625049e4456405875b8fea1d6a817c6eb0b011d7e407902f0a3f1e2c3af44cf899e1512249c4930566147a889c07b0149444634685c90d4d071e1c483830ade071a887c31f06360e82886c3db0661442e082817a8c8f162c2c686468f631e9c40387b0a21302344d041e58396009412481e4a20f01ec06a510580f60342360c07b01511afe35f85970d81194e7b38f690ca63d92881c1272205160e1eb908c8b03160c29485808eef1ff43bb51038abe0fba880c6bd0d760cbc27a50ff864a13d20d7c195035d43f62b7857aa1f701ec05350f9833606540534f7380f6034a7a9cf531ee543de0eb8231003d36b63618daca1eb179432250f387ae0fd200cc0190b4543c62f1842b880610aa7cfc6cf0daa3e7a877c5ef0c8943b6201804f085943ae16483a0a1d307542f885a2a1cf03e403850e58be2015410547678fee1d9a871c60303f6438632587daa1bf005c00e80d2a1bb35643618d5aa1b71b0c6d950d9845e0a2286bcd6d05ba329286ac11b0d363292869c409006a108a76dc6c31db51a462d186d90d221512868c3cb07cd433e48b860112691fee1d483e88e0b1c143fd44178802105a3ccc7ff0f313a3686790d11d1a084473e50d1843e086473850cf9ce63a7410a8e84a19b072c0f250cb87621b7a347c6d90d1d432667986c919c5431e20085ab088e105a862cedd0d923b52347c68f0a89430e117808101a137666ec80e501be382a6eccdd901c6379a85ac105027d02be227854908cd02ae055800f015d407e1ee901ea02b06441e8814b037511be0c883d3017a06f2234c3cb21690ffe1da86250dc507162ba83eb0fa21f4c3c34147832e07120a0c4690a4211ba049c5550c3e4052004c1410022051a002c009000a117404943fd83a600cc2e582f303e901ce1ff838307f901c6039800d00e1430601f841ea17f01fc054443780c2102c27885f3086d3dce7a586cd1ee53d4e36a86c91ea510762df841ca17b0754190820ca17716b40f247239c1a1b5470346fd8dfa1c8a85cc2d1074110d620585e9086942de1648332a16b0eac1f550b38812074c020801ea16308bc12f4c7998f631e42a250af8b9a010421047958f921e523a0c8010e8142b62f490aa8e8f041c1d047018e021d1a042c19b010910c62058430a157102c21950a98bde429e2fb828aa137102c84d470b8e7a15d438587d4a14b0e1c14750958aca15ac5764733a12a1cca851c47d21431c1c39c509f8c2a191284ec47d0f5e200a84dc5f7086542662fa820ca00715748015097878606b284ac8110f95424e09c8127003d42460918133003d423e2ce86a6a11b08bc14741ad8abe06b2845c40b086d422683f8574a10f102c2fb8436841f07542fb820ea10b0ef41fd47138fee1c4a83ec19520f91ebe40887ae8e431fac39047e38fee1f8a841c68d0d491e3e400878ea10317dc10647b38e521f32383c7070f6541fe80887cca0fb0ef40d7507b8f2a1f243a250798776411a3dec78f10021ef2395c7710ffa1caa83bc78f10021f7283ac1970336034a839ca8d0bfa3dba838c69d07621b82837c7710ffa2022836c22f051541ae2de86a70b2e1812834c58b0d79419e28a8bd2a0cb1b3c3698eaea0c71b34772460f8d923ad2306c60d0b16183a830ceb30daa3b8a82fc5970b3a191282ec58b0b1a191282dc2c305c94166384880ca0af021c30c9046a0ab17b435e50538bfa2a32828c5e50c191fce38387f2a05b0ecc816504fa022410a826c3bb07e9410e1d79042a0970d9c803504983ae07641d05047845e0992822c05100da003c06950438ab21a7437050418792408a81fc70307d140f6383871f01d540ee3c18729900e1ca281cc70307cd40de06781c6a06b1e0c3b7c8070edd40ce16282e6a027404c3355031821e1a5c26d502f8c42093a816c5590c421b8a804c2c9100b08bc1df83a08fdf063c2ac81a08e1b0d4434e83e70dbe1c0e80887828a3f0ed431086690fde1fc438687030f5e2014371851f201140ae1e09029825a0fba813c3bf04c940960d781ab0782050a811c2c5062940862ac86e0a03f065c0b081c48faf16f430247498b92108a326c73f0c971ffc3a440d98c96165432640d781ae005406c47898e161e2237ac6f50fae162280ec2810fde1d864088760a037041400f5019832e071a80bc4bb09b5405633486e320271fc4808c8071009403e3c0900d90221cca39dc7d30e75402e0438264a013148423f500787720fd2802c37b049d400e1e181ae8e5f0f2c1d4818f052e0fac044878703461c26384872ea00303ac7ffc729100e1c727fec5630ae906b60ca812f03590fbe0ca81ac87db0fbc1ba83ec9ff706442b283cd0375) (q (ReplayFast.packedGroup 6 0x199487041298252043250bc027217527fe2da8418829f053c50b814b16f5053e0a7814d13fd342e68586029227244c543814d138939c613781fa9c8f179c3054e1f83820f741ef82069c3b0ef41f74e0187b20702685c5a5084111c61118e72800b380423b8471000a342c73d4e1b8596043270cc5e72299385e5958155161137be02a806c9bb70b3c086447188ee11c23fec7fd1e223bec10c8f029a17394473c8d0788ea139c5e448f98f461e423fac421083e172426d45858ade070a26ac4d50e9111de02b8430886b015c21a4471a08239ea141c03504f316fc21042759a12342c2a2419d8df61d3a002ce71005e0014873410188ba105a05fc4170b0a10aa002c0bf00a6001421a8e71005e23e473d40bf80a6001421a8e71006a1fd473d40059ce200bc01a80210022014c73d906522c237bc0bd817f00e239dc002832f064202fc70f8e1d1bb6386c70c85d721761e3c70b87dd0cca088c88040bf88ea3c7479186cb1e1d001606e81b3006200bc01a80211cf6380423a847108ee3c746838df11e2e391c77e8077080242ec0e680470f1a1e4437987170e26040407f8005017e067c0ce827504f20a0a73bce711cf600d401790651cf62f0c73b845d1bbd37be8b08e7b1ce200d4017906511f3019c6f788f91c0211d473c4def9bde3802832c05320c937be07180e11bdd45860298430a24f41dc88050e1a1c24402832c43120ca3c742238f169ce3014c738806f031239d2890c5d70855445e023826f0bb207ea880c5ab0c05438e2f7908a9e4f199432e8f269ce339ec02984311c02410473c8475179213947418a83065e39c410b8e72a17711748635065888210e478c42f785ee135a3a8c75121e141862e28420a08310fc73c5037900e1832812c6730c193bfe04b801e9df3461c2f1826f0ea1204682f9172900f1b9c039480187ba1ffe2b790188f4315740d547518f421d440fd47fd8ffa3c1c10b8efe8ffb086c1118ef88fef17c410547f5888a10fc78b47eb8e42002a0abc18502ad1f662fa91008fa7011c89047d1832a40923e4c5d921c51f1e2d391668f8b0ed488b47c3a0ca41823e0c65722c11efe0e590ba815f121405741a1831e06820dbc191036d06f60c881bc83c7072c0f141e9839607a20f3c1cb03cd068e0c781a2834b063c0d244138802104a20ac4010829106e200841a8f770cfc82041bf832206fa0ddc191037506e60c881b883ff07340ff442d880610b20fdc1cd03f51ee61ef90368853100c214478b8892449a39ec78b0e791cc63c587308ed71f4c3b547ab8fa61f423bfc7d30f551be63bf86f88dff1dfc37f46fb8f921bea3cfc7c90f3d1c563e487148f531fd43d447558fea1d5238fc7f50e3d1dc63fe87708ed3201c3b44759900e1d623d3c8070f4d1dee408877a8eeb20443ba44b98fd612e23abc7eb0ead11463fb84508f471fdc3dc471190021c42379c7ff0de516263ec85888a4f1f1c293477d8f86149a3bdc7bf0a4d1dae3e285268ed31f0429344b98f7612e2228c7a308a10e063be83808eb31dec1c042c78ed60b1a3abc769058d08b63ab822c8df31d64116400b8df2002a37bc6f700151bce379800a8df71bec00546ff8dfe002a896c5c32259461e2f1804f08ea10aa8a9c19522a5455e0249156860b102c18250e583aa43920f2c5b303c943c602790f088df15ac23750c188124302801c3d720991076204841c88ab0654801410d8332043211cc1d70471082e0ea820a84130754104440d881a11520d4c195035106ae0ca81aa836306540d841f583a607d20f8c1d303e107ce0e981f2840f0754103441f8812107a169c1d905a507be0e981ee8387065c0e141c9832e07220e0c197038140861db902088431024210432f80be0cba85ec05f2179083e031820ea15f10248574e158092013c70a5185897613ca8c1c159003d4606061801e84d3157c0a1426384c60e1c13442838a4e0e0414187c4a24f00ac89350e38432438a8bfc05722fb17bc85550098b8a0caa142c3db20110a0e3e9877c841b01540ea90e50be20a0c142820ca2f70b540a1517980aa44f23a8c77f0ea1459e1119166a2ef14ac279420d841a45d618b83a0a26317b48989054a2e717b435d50e3839a09c432d90e2a2e34384301509980d2003c06a432f83aa0cbc84c513d83aa44f2893c4010b56449a8b7d03b07c945b6201916ca10f018c84344d382121512267c4d3099d1066200841883fb07340fe516d89ce10b2897c1cd225d01fe03f8544a2d7017484551698b56174c32d8602a27b17d489e51678cc2180a8b2c18b22bd458e2f484338816015c21947e190021f8238bc7ff0e2d1fa63fb87e8a2c3091c2d884632295457e018806e8ef320443bc8380a2bb179c305858f0d79456e07e8185098e00ac08e51598b7618543368630a2af177423d842aa2ab1a3435e508183aa4202270c18700dd137626e852b09c1108e20484228e3310ac06087190f39454e2af81aaa2a30e54144514f870e0a228a6c60b0b1e1aea8a0c3d506620e141fa47258bd645020abc02b098e03f420c81570f1a1ffc392432b88120caa8a5c6110c4d45262cc859b003d451e18c83a0a28b09ac06a432b80761082194c32906560e828a1c1d5041945062df860aa27f09c431f513d86460832324c66d0bca192289dc7290e6944e611b83a0a26f) (ReplayFast.packedGroup 6 0x483e09682fea41b0eec9055201897613d28fdc69705fd410605081a896a71604226c4a908991a3e2ac868e9687113c23f49a38bfa1b5a4cdc05b003d0c4e34d869d16a509b61368312926b014406d47738aa241c225ac56f203d119e1ef899a889b24d41dd844d08ce151c2bc855b0aba01cc1fd833d071e12d45ba89bd172a3044347c2c507621a8408d82e70ee61dc43848809034a1b94267c0870c32099225ac4670af201cc2ad920e88cf24d41dd844d09022f6426789a3168615dc25a8b7517f626f45ca8c0914720ec4162907106861a7422783d91012202c3ff87710f5203cc34782e708ce043c08d84dd182112d60c889a316ea2fec4de8b9518120ec41629071089e15ac1a1869d10062024405877b0ee21ea425a82e708ce043c08d84d918212d0e49a83bb089a1204905904107f60f1c5fd8be1172a30245a18a39089e02f48fd8b57182d47ee2b58155084e428c0df4c03822a0682577c5bb0c5a165430249a38aaa15644d14947a02241c2267c4cf00e60d9c900857c899f2fec49a84810aee133c608851317c1133e604844f0aaa0eec5ec89bd031e0edc26786972042200c405880d0f521c24233894709b212d425d877b0ace305a4a3c10f0341133e2278555128e42bc23387a910161b8c30c826304c202641ca839b073a08cc20684cf0605251e26b84dd097604d44a34467881e119c30c846488cf103c8578467010e098a49ac481180648442bc893517f526b62a8869b0dc124d61dc8555126a484c58083ff10161ea44d68c089363149423549ad8c4a155422791fa926b26b41f7812d126926b64d6844f160226c45f049ad95de2ff44d68625076a483290ac40f021e1362908d21117f5484e09d83eea42348442ad863316ae113435f8c1716022e5431286b31dd548466018073241f0d9c49a520d8aaa1a6c372880b0f5211ac0a0844f08222f2a905c3d707f5481e1eb828e9807300c5fd52038aba3872601cc0916022dd41da86250aaa113c2408c030d3a1b9440587a923f747ec23550cf8a66135a7f4c2c50ef1300e1da86250aaa12042ae83bd035e021c23587a910161a743724b578ada15f248bc91708cd266e06587fe930b156c2be493981960a3a48bc7a90e59113624083d50c1a401c90185790aee245c1fa838907160eec1de8bfb0c66113449c49698be610ca49ccb010aaa18941ff892b12711136226844f0a8a2f2c2858513180612ec5fe493988d61194048899b130a11244b483551f25245e30692030af2401c240836507e6481c48b851b16ae2f145e58adb035e1554312844f010e419c1ff492b8efe203248bc633125624e448b90cf123e1a740ee86251fd23c94904c5cb03e1481e5ec894f16af146c5e2855516ae266c902c3b120e2045440687090341480e0398365240215f42ad8934a40315b44a351ff8c4a0ffc048906790161ea42354bd9814206ba4a1c25f046618b249acbd9126a144c4a14bd98a36419a4a3cbd9126a142c4a34bd98a1e146c5ec468fa3fe099413180810466172c1cd840d0d1e1a9a8ffc5c30d4e1674316500787aa0d8480351fd807a07ba8fdc091137926c6312855507fe202c3d4846b08ca024420889b0a3f317040f851f78aba41f24d6caef17ce02444d651f58aba06ba1fcc3d506ca0fe28f9c71f0e71470e2dc91c2a217061c88551f18b8247be01981f2a3db10d40b4806ea037016480d51eb8bc607ea083c10705a527fe02e917c8c1319d4304477d899627fa383c7070ef9462e02d918aa3d30ef41fa51e7807207ca8eac03d23a945ee2dc917aa3cb15c480c51e3807a172c17c81f4a3c300ec20f44ef89de422a8eec5ad238517362e691dca3bf16b42e9865b235e470a8eec0410845476e2dc90cd04761b02195c5bf0655135601f84d4a3b311ac3d4877ca3af16dc8e1512f8bbe44ba8eac5c123a70bc40fa41018b7204028e8c5e90609473e2e0860aa39b17dc105425985de09628e5c05500dd472607a9098a38f199422086028e1f1bcc3878094a38b11745405077882e41dc301514580a203c403d9144a387009412190cca38300ac16e81e6a37f172c0fa51bd85920f6c19a51bb8a5213da8dcc58b215546de1df9046a36b057408651b380a6062403751a3806601548d151b18b8207ca8d7c7410fba180a8d6c24308ba2b528d5c5330af546a601685b9234e0b743cb870103cd469e2638418a34b087c22491a484b309640f751a58b72433483d8418a34717ac2e091a1a286082c0fa828503e5467e2e681f4a33b0eec1fa919b871e09928ccc5cd03e5465e029818900d1465601981eea327015c0365191806a01b28c7c02d0b5a180c3ee8741219a463611d9124a2f700b420c81e7098645ea5bdc5d916f51d462f1804f04e211cc3a84415805610528a2c5e3009e192c8a281fa9a17175c220842b0f321f6c6855181820a4604885518b850e1fda893d127142d45b6026916ca0cb0d941fa425784ae185c83243f787aa0fda8c4c02708ba02fe25287b70f6a1e3c3cc80bea30f199432c8f0aa2cf0b2417d51618bea082a8a6c2370b454386086801ea1771654316506580fa08e2820c3d907f523e647c8a169e4717942dd8f178cda181a788c45b218d3c3e73e86d51ce9105626384149dfb16ec3034efb870e06ba18cc31902fd3be62ad84d89cef011c77c4b7ba22e))) (q (q (ReplayFast.packedGroup 6 0x82a561c46322fa2b5464b843d1092327a42cd17d15aa216448dccdb087a338a010c85915aa00cc0ca896f0042291494c918b1586246c08a811708361e5c380860103d23432561c0671bb2233242cc035006600c442c85e5224521660ca896f071214c41cb853f0606137c55c811b15c120c60108035006600c46188d111846216461e85e5224630746118c31071214c41cb853f18920c0c26f883090b316c4330821f0f7e1d043ee917d186a10f42eb860290a7187c56148498cea1832068c3890736099440b839101a20a3c6758657006a00cc688884901ea214c56f8ae70d0242b466f847319b521260cd819707360e4406880d3051d20c626582e315791d963a08764904f1e7c3f647e38bee0c12068cc1f102e00d41c4839b04ca20c467586570c2234440cd8197104e21242d981e50e861f8c3b387c10c4e214c42880d118c9214613980df057d212601a8d0508c62912413c0351092209c6824849806a087c1088ae908c635e469188338bd6082a418c033102d209e2318ae8902f0e241cd82651b1220c41c4839b04ca06641c8819b185634444288833051e0a2c0ea801f0812205c4298827188a195c42c929b187a19fc62748278812118c66b48179a2206544138409188235f4045845d102e03d46d348339a2206640cd8849106637141388d3303aa007c2cc820a906721240cd819701b606640cd8c5b03aa007c20488329a2334449508c409a23090c1238d1098b7316c139826f1a6d316e2a185390a6214fc62d8c7984e231e26a1c19b032e036a615c389073609946a88d43185520c61c4839b04ca20c46a88c2b253a350e67f82490332066c42884631b72350a94ec389073609946c451339a4609bc6324d898332066c8994c75984e084410c8c23236230f2418cc7507120e6c1328d890332066c4188245048e308c0e990b3003e30c42058c35253a214c61c886b887221aa94ec247184e0e6c1c88d950512306c137862510b944ce0f981d30b22007a418c389073609946c48c75226621344184855879a0fa2428c1990336213c428801e90a7214c22f845b1861214e61c84631ae921360cc819b1b2a214c00f885510a24a74426485390a6213c425929d8906337a418c39b03320e440cd819705122124419801f10a620c494e884e9067065c42a885110664a7605e8c6508c6306a94cd299043e086467d52999a1a08446975133833606646dcc409003e164c2104d9581ea41d263ac389073609946c48199033636e400f859318ea10846be4c759a66074c68882111882166c8e1873f0c9631d48558d9498eb066c0cb85e3009e31d26dcc389073609946c48d331882066c0cb8409081635f46ca80270bc6013c94e8d11048616e410890cd0e7e192c63ace7103f644cc63a40d181ea03426c4c1990336075400f85911b1231046dc81f31a2136e62048d7d0b2217c4121885108ba369c94c86091b714a662058d9508124a646be4d898812102c94f82450b6621446c48c31186a00b49518c3d0cc2175c21e92a5843e46bc3df52a3881209144288d891862116c9518c389b130914204846308be35d46c48d79254719d430f88589b130914204866110b219dc6c4529f8b22102494f824710a2118c0f98d04a53f07cc611529b87120e6c1328c4118564a6c6228c410b4e0e241cd8265185606641c8819b184e0a2c1388849048a308c0e990b3003e30c42058c35009e10f43e448498332066c4248847003d4a6e0cc819b03aa007c2048c31253e4a6c950c24518454a7e0cd819903aa00cc00f929d8b2207ca94dc40b186a4a6621e884ca52f02440d152958c8642aa949c54b207e1b8a948c1d703aa0a22041c55f010601ec2a2838b035d05ce0b68173003d4a3e11a828ea51b1524924417587ba15c40ba8146a517153493d528987ba05840e052878ae2058c0e152858ae2058c0a3528387ba05c40e052818922158c93fc54d24f61ecc2ba527d8a7614d427b527b876602240d146ab8aaa419c92742918b3a1aaa146c291071e0a3293cc12f22a5497e1e0925ea4ef02c40df5275825e1362939c4a90dd549c62ae902aa4a71a741da86210dbe202440587710eb6494a937c6eb0af9493634e8625249e1c3440188090ef21dc4926476d8eea1db2936c5f5041149ae2a59070a4d308ac14c87c4a4cf130408652658ad62f32931c6e900e5498632886e89fef1ba47fb525f825a06a28fdc10f23f549761eb904aa4b71554371476384020dba39dc08704a10a06140873b0ec549660fc827c85b30b640d2506fa0de0b9292bd24f20b2069292ac55b16ad494e15681dd049a0df4172525183ba0b92927c6250aaa1b921ffc55507fd49361be823d05c9492e1bc82e4a493113c235524784024432314c62b0c52168a922c34d21a141961ea9064a4870f0c05081a9023e04ac03290f7243d490604f8099003d48fe80681bea47b1c0c370523b8ed6203291cd0390dc148de16292358d421dda919c3e724631c0c371522f92561192916c44f08c948ae2ae845507de00dc04d811f003d486616287778762486239bc3d10ad2055435981bf062a1ddc39b52298b921082910c3c32441489e25e810ca44b08040648288a44712a42c052218aba2f6290fc0a10352099412f812b2435487612f921b8b8e07d290cc2e70ee220243705217876e1564908c6190dc5) (ReplayFast.packedGroup 6 0x150e23d8b2a81a300846678c1f01be014462a4095805a16e42e291c2804303442cf8543012a0084667839b07121c640e981d504be4a6441b885d1036090c6ca81d5184e0e449488c1b04de20ea40dc59b03a642ac41c883c8e33206c1c4839b0e3200cc12f8543012a333c4208c1f19ae090c64587430ece290c48d917d193633ac62a865b10a121060198cc490371c640198543199e087c66247198a86333c0cd8199003e1c642c88219043e088c40d806e907310f4684481b983a33146648cd303ea0d8c8a147198816025442087019236335a2a1cce3012b008453080d08043034404a80210a863c8c6d145438a86075443280211aea333c0cc819b0e0200cc00f840b1b1a10f442082231ac644f41fe8dad1b611c060108ccf0a8602540ea88651aea034430a853107360e2429f825f10be39ec10f8839148a00c45218a3d082218c452485c309bd171683d841684eb322c2d691ae8043150c0ea8865004209d42e28441088e35c22e2c2750042150c04a85f1041609ac6678c1f01ca18e40ea886503ee17146b88d7d0bae012403b84750e3117160cd81990a8607542e2801f199e02548c58c1f01ca117407c881a8b8b09d466780210cca03442a181d510ca0254791918b183e03941cd83890066097c2e2845d142e1e443cb87a30e0212946458c5908ea342213acccf004203442a181d510ca02542f88f230416307c1cd81990712066c205801f0066097c13a85c5142e1e5c3808c8b19891716019885d11f2290a13ac665088e4a5442e88f9149d0086068854303aa219404a8f232316333c60f839b03320e240cd8d7908ba09d4205801f006600c412f8d0d193e090c2dc802084eb31bc4328d791b2210e423a8bc2812b337c66785430b8a09d40ea886501a20e6c0cc83910336065c04a85c7006607d460e801f0416450c14780d301ba401c4218cd708ba307a421c40b1086218c15b884a812b333c2a185c504ea0754432839b0712097c84d809515be291c47c845d1846087c61e48f99af2087c6824095812a23e422e8ad50872111c6c848f99ae211cc6c04275847621ac13a885e90d700cc6c4427583aa219442e8275088e30f41218d0c84eb0754435909b04e921ae432885d084a21ac6118c3d012a087c541486b81ca090c22e8d0d1a2a23e46a8485f9872090c73d485d90be30c2426c5eb0b41212e66f8c1f19b633ac66b884788e6001e22e80068c0f19e430345c58a8617ac06885a18b76182a2bfccc5043a334a2a1c5a10b8a16842bf89ff19b509d62a185390a6214fc61a824304e916861cd8db519be333c06883910512212c2d08c5b0c92211c4268c8b0e8a1e542cf8a1722652136637826f1a5d211e67d826f18b1192630a86488b43333c425839107360a242bf83891b6a097c2d0859b108e090c8558d088b43337c667884b07220e6c144857f071236d412f886510ba168494c8a3b048634142238d0c8b43150c29c85310a7e1684856884c90cb06640cd8409006a007a42ecccf10960e441cd82890afe0e246da825f10ba2952426c84d1a4d217694c85430a7214c429f90ad1a562136108827490970e441cd82891b6a337c6678c271836308c108826f0b43296452a848314ad15fe6da8cdf199e0e6c1c8884b051215fc6138c1b1846084423a826f14b115fe1c8839b10960a242bf83891b6a097c66f8ccf087e1684426845d1a66039467d8e1518b2178c23a807704de1c622d0c39107360a2421f8199033600d460e801f0b42216c3278c5a909b34146328d23048611d41378aac909715fc1c4839b1b6a097c66f8ccf183e1714426884b10ba110421c8d7890bb4a648e28cd6909706640cd8035003e10fc42582431989213606885bb15863c5a2e2c39b072233fa2cfc5c5006a10822bfc389073636d412f8cdf199e034429c83910a62102400985910b3e18c4328884d1862309c6118c750872013c2f1802d0ea231148ac866f187a44043ee87db0f1e1d043258799218e1efc0fd90f1052e12141fd857f10c9213642e8389073636d412f84090026337c667884d10d6217e1218d0490bb167c1c4839b1b6a097c0688591081218c43288cdf199e0e441448db910ba316c8ac929910be34bc69185d70882449a42fc5e304de319421c8c6f0432449a42ec85d10be117423a8c649b73309c60d847504de217a6daccdf033606640e98033003e36d460f819b0332074c019801f216621ac66b4db58816336a6d3c1d30066007a41cc199033620dc41c801e947b19bc6da471185be28f204acda71869001e21c8027094a46243db80070e2202526d3c473188935f66c08c652316348a6a8c65d08e612926a1c25f0c6534de72384f69a5734ac69191ad19f534ce1218ad499ff0a2c6a148e391c6234c464829b11e5234e14b82a511a5238e4628cff11c53446847862e99ff0ac446c4c9b87360e440cd819701b6429c1824c978b3a18d2647c04f0f91322e10f91dc989f18548744c49842a33fa620c3230d7930ae0f5825e90d711744354c1d8332066c8a44ac387360e440cd81970bca17ac14580da94c319ec30648598b2a18d2418c5bb0c0b19ec302430b86162982068cccf01a2339a40bc07701be0252068c3890736099440b80d1106200d466b80310066091c231885919162b0c64d866315ce291456a82110872323c64b85f1252a)) (q (ReplayFast.packedGroup 6 0x44ce0f590fa9b73157c6dc5127a03201ec6c05117a03202046c0510b8d4a0bfa87cc125026e007a874c35b069229ca873d03b07d5432680783eaa18f429c1f550b38602314c26e50a7a01e06f284dc35b06ba24526a6c5550c4a3532847c087149141ee0fc83451e5d39c61ca8387073639c283ac0cd003d404e090801e9f3f188457240ed816203b2186c5550ab22682166c2cb003d0a061df880520920b342d1427d88de0f4c14041b784fa0c340db4f17856a0abc5264efd851636d41474e71a09245341d04e17970a02d45004e1585460abc5584db99b720abc3e283ed17da37163c1901114ad36e61d58ac715e60f2481f8a569b6b016c8a14db1835e0fbc01b86c09b5b0abc3e24da783f20a7c7424da39bb2378474d80e11c09367616683a09b330e8482482330b4536467028d91165a02d44f74d9583da098a6c8c0b3016e289a6c6c81b2029362611880d49b03051c80c805901a935f600e817e9af30ad41518a5c9aeb021c077426780aa081a113c71f0eaa03bc113808703b6099a6b8c0b50ad606f26b1c2eb0741355609d81b09aa30a8c2344c318abe30c26a6c08d1a8f1224924477f8c4a1dfa69bc78907d134ce2b481bc9a5f0f340de4d2b829606da693c729202226b4607855f19fe26ea3e2c3ab07fe1f14407837b0f120faa691c3dd074134760a4818c9a2b0f2c1e48b41050a2e4a634c3c118d134360aa85690375342630f849d2026341630f925a99ff27a45fc4cfb8ab249ea675d02d0ab2416493d4ce7984e26ea3bfc08d049d1d763bf875c99c704b41e081b099bf0f041f74cdb877e07b4117826099af190432185a299a70ad45524ccf983a490a664c4392311020e0ca8082998b0eac9494cc3805a469265fc5d7238d32f6223912696f7111c5bd4cb98b92434a469c2a311a532d625d9274996312149464caf86aa494a656c3c1241d300e1d78c029957087c8ef4101804a040264fc02b234d0c6608583189937011c73844b9880e12e2163c1d1058d1d5e0e88756845b073c11646f9839e1be2228c40508a131161d98c4494930edc5244c8780ae212a63fc04f23d51df6015877c89df17bc2774c7580a6442a637c3b5249d2f661e18bd898d3157c909425980720962632c219222d317e1ec87fe8e1b0eac3864c5b88f6195c2ee82730c2218fa62cc6c91f3d1ee60cb87b898ab0ef40d64c5380824662624c3d9250931162ab9296987b155c8b79296987315bc2be4c358aae0fa481d929698630fbc0d7807b2125309e1db85590e5240440d091fb2041308e2a88117076e06824f4c55713d1307e1e1922a983b028492f4c1b86ba0fb25e5c34507d92ca61e081ac8b8b01dc01185c4829b15a40a681ba9587113c2a78526955b05841ee833093370a2c147807b1335295e1d589ac949315640d149e98116068a489c56b214606e247cc5c704b607ca45fc78f0e8245ea436c03500dd219601685b90831216e0298105030e05fa41dc51b0a32143c5eb47018332066c432454385aa18da1cbd17103f500863808021072301442a1402199ce0e4401080570b3e0e5a010c8f9004230745249009215620ec6c684451ae120ee21d843f1ae90e5e66b843b19b50e4638088f9072e06640cd88bf0042292462a8cdf0722007c205883b10d90e466678c5507220754948885b04de332245fc39b0a720e4429f819700ae01540298065051213d452a891314ae32ba380c397155a008406889e900ae339c38088be94af32b41378c528e03167c38049e9955a00841cb8ce71e46295c1c8805507360144144805713d2347252bc02100a20e4402a839b0512316c52b4aad91f243e2436c199033621b4438801e94af034445c4a4981ee43e2522c02d0b7243324f4cd471aaa014462f847b04f6296200cc01b003121ae2dc91c090cb074c01c801e8c0f16ac20b4397872e339a2bfc0390afd16ee2dd860690c711d45e4485f8cb22f2a426c1690319210e0c380688aff171c12e81f2872f210c6648055072e333c010886b0afd210e1cb8cd3042e333a1cbc9e9072e44f442690c8872f217c0c485390a7e0e5c42185bb1a6e10d2421c9e9072e102c4218862872f27a41cb90750a8703c4010439793d2217c3f585bb031214e429f84f507360e441cb8e47067621940338c1d1dfa19b4144854290cb219403649e990be0624028805500ae1fac29c853f09ea0e6c1c883970b763c8c72382930676150e2a18cc913d231a46ce8d9904f60c3c2748b0a93d333ac0cb891b18fe139c1878b90923709ec23d8e1713d1150e29c839b07220a4c29f84f518a632b465a8cbd1986139413d854290bf0e6c1c885310a7e217c48d805100aa015c0298289195a32bc6298cb5043208441378cb919563c8c8ea83fd197a0a0c6438cbf09be11ec6588a3d89962ca248dc021005e01ba435c25d10d5217e42f88f9801a2196017802090bf217c0a4838907220e5c037805510c616ec723860d067619e41fd837090c74a646a68c491a39217e42f85c703e60974010805121cd217e03880f70042015453087ea90bb0e6c1c481950336029c055885180720982425c0f7005e01b2421c1990336369a420c05f0642081a41ec2f109b520ee23a8cda9073003406d48378ab20edc371481ba01e0fa2031c06323991fae6678ce30432332238ccc8b0eca0afa2e2c7eb0239) (ReplayFast.packedGroup 6 0x296927802f002a02920dbc0ed1bb22d0457f822b076a06dc51b509b811244226c8c6990de91cbe1d383ea84971cbc6c886ed04960f048e24e539c2a479c17d4d919ca6037406b8d90a07740444d64e1585f6172c17f472f81da01cc3978bbf00f2426c74a4d238592348a397ce150e5e2c5213ec22b04f9394e5a080ed1ca506de05991cd036e1c6c07347eba3e6039a09fc031027d1cbe1518299159d0bf68a4824e849726ec2ac824b16821cbc929424b81da092c58a8acf011233ec3f58299241d092e5a083b9031e496c1db925301120a641158cfb0e4e1cb43ad824b03b60bf416182c924ea1de260dd03b18354a4e38183eaa5231c0c810528d87b2406293ac3cf172509f631d827c836f06dc5c9525b8d2e494c4dd914da29a33ea929c0ed15fd491e1ec904aa487088479942538e62094a909c089242547769218334a39b0f4c51b50c39402458419a50998a521362791c53d0a5e13626eccdd91ca70a6414f8a4c9bb329741558ab09b4f0d1c74a4d8985763a9a67fd03b07d105e61e88178822f154c08b81a099a7014402a8288995b01e45df416582ca491a102c3bf03d64732076ccd301da08141eb8bbe82f31c9c8068178994f14d404d808498570edc4f4420599a608145df47ef854e3a9a3f5c0b717590a061db87ee840b03b41ea826701da0f545c98aa51b4e2d02076ccd301da2efa0bccd71175903b6653836701da05e411780dd040a329c1b0864101d9081610283bf249e30aa076c3bf07f6329c1b08cad02f208bc144906d077e0374374866f0ce646dc1308f7303a6006c14081950fd627345398967152a0f441db8d7101da1cd2615cc2b00d132b6653836702f208bc14480cf20da0efc1fd86e901ba19bc92791b6994f400c0bc4a0185920cc20bcccd324a605e45df836104cd05e60bc91dc85d70edc2ac8cac84a7203c3724179a4a60d841b38d8902f2094c0298a0114ba2c3449189ef0296395472982111ca1094e0bc83bf07f60d841b382eb00a6280452e8b0d124627bc0a58e55194e394c65482b904320e840288b3f1cba094c33f8dd89403496c0288e0519fe02cc6d38a0082f30efc1fd836106ce03740bc92752132097c13190c3251a3c8c52e8b0d124627bc59f814b05723952791d25b24da38147918e8d19fd426606e924e82f303740bc80689b13494c1b38d8900a6037484c528d84c619f46d1527b828e016480c5117877e04dc05181a8a20f01a49278031035136261df80dd24f6445c0e091071b12097a88bd27b24a60d841b383bf01ba01a4927801104be05fc2b89116a4f7494c93ac36701ba07ac034526d9d0a381413d8ea0a20f441c0e0525b853e2a92929ccd3077e0fd45df524f805e01aa8f5d099232e014c007801123d605fa921c5f500b6082a91ec5e70d7948ae0289106a4272924907cfff01cd47ee31d8c06a3d715c46c050998382014484c51df80a605fa267c3b7099d47766698bbea39b00bc12f51c7802205fa8e2c3d907e947061478289235f17c4320c05522850a0666d86410c86335c36c828099a70f8c66951ad81ba01c28d2c179232d336e3158cda9aab157c6aa51898aaa117c371420fa4da083c103805f09f1334e669916ea3070f241a383e8a2df1bb4753513b87561b82873c079213640a63768eb69ed703647504f17826a0c026dcc363109906de05981b69af3439c4f44d75a27627a2693c0891bc1339e2fe8e9c844f0ea44f4407980f2339c1b1833d044e36e268ac03b09b133fe52e80b31399089e1e08363067a33fc1178bdf17262a945fc860109320ad42aa822699ff0f041d58d7907da1e0c693902899cf01e41b18cd319cd1f161e68d70891f17ec335407999fe01e43e28d15025a0f045ef8aff146e301c24783cd016a35c439a87390f4e1c7c6ba81b1010e0abc0754d758abe2fe46078625011a126420881409a2b0f041ef925f205214a4892901899ff01e478b8bdf1376460c57f872d01121c7c077848f180d07660ec82cc99cf0eac4dd8aa517260d1467f83c922dd2f2e101906c89670efc1ef925f2052026c05185290a5e1ee4402801e80f3037403c8bdf0dde306425082bb09663daa113c3ab17960d143c18785044e40449084cad8dc6416452440eda0221ca42ac8a490dc6021c30c91b680f31f14117807917be334c5fc84990aaa06541d580ed07d6334468a40ed877e1e0c3c290110e3e1b8c30c8d7504c901e632887c517be26ec66983bf04d601e41e383cd079228dc5c9819702c20b241428c07184e14dc247871d01da072203cc3ab00f20faa267d0110e520efc2ac8c2714921b8c1ca84ce8f8b32b470a8aff0f8a2fe2656d1a50592339c65686971af20eac5a08bf908d2155491e4ce79682339c8d242338db608cc1d04ce787960a8c1df82c907560fac6738782836f06448068761036e1de28c1caff19f626ea6e2c15f23051be61d58dc507d501e62ac83bf04761e0c8c48729202229244f490210dc601e42d786f8a34f014403651a58dda43a475b5199a1ce1fba863c569218d40f681e8738a2330564913447d891e109c23e47e78976446237cc6130df21f9c31351898f061e040c78c2705861de28bdc3d3037920160cc82cb100945c62ac83b7229a068283ac0cf20e924ae1ff892b1a9945660ed82faa29b416481051498eb61cb26dccdb92055)))) (q (q (q (ReplayFast.packedGroup 6 0x48c88c430d8a960c3261cc55b187113be03084ee87130e6c0108619071209928edc3b52499266e01691da83af075c4cd51818786487a05fc439017d016602c918082af10040ab531987524c62990c3cb07922c3a98fc3b303454c761c18334a637005400680aca63333fc0d151b5824246d298bc5650ac228d282cd05907fd05361e6814ca017309c524839520151fee1e687faa2f702cc8bd53158bee168a989c5192623145c49b530f87520712845c58b21154c3614c8ad2a617118c6f35133877e098489982649aab0f046aa4129897a04a2691c1971a4530d61d98c34a613171c31a530791fe125447d51b5898246d24cac517132937f612282431bf94c1685790d321821724180530391aa239414b88f4987b0ecc1548c3ca60314242888c0c992f163c64b4b9b875621524a8c08b12a10b2e28b8b9a82530b2c09451b5859646d242cc58b10b14bfe1e683eaa5f742bc97d4e8f85e23a3a97ecc5325f7136417c84d69b330efc6cc5013806e404a97cc031202601ba97bc2cb06054bd619e83e89403056c50050898aca422249fc519127d43860c5818921c14bce02b92ef806601b24abc08d0112255a853c3cd214d24fe2848511127d358e01991a685df0bbc6b148d993a62362949c395070e0c0a5d9c5090a222eca824c2cb0242043245ec05900b6280245bc8b711793a3e85782f309b90b3682482cd0741279e139826f1d1d23664eb89e7053222ba45ec8d925de22f452048d99552294c15588d8916f4bc445b510b8b2e162c35249c387564a4c89d48a99152270c456c2a3056a26fa454c8ad115e0a7445449c393ce0a7c4e14a5794ae0eac81f49d3a216274c15188aaa2170a5c15788ac9c2b15941e687338aea1ccc0de40a980f600bc0544b998a2e14445cc48bd852a0a6445e48c58a560432346c2ff0d1a385488548b7916e231415488b8a5e30abc15182b5147535f600a8d7c8d5718941da86aa916f0a5c14e88b6a5df0a7c14a88c8a5db157c5ec476d879a28da173c76d05cd09fe14a827ea437099401e921a84ff08ac13f52eb86ca01ca873c55921ce40b27bec63716d23df2493c92723fa06a2974c3a1062e0a22973c5cb0d4d2da634e8b68996b157c65a52e58abe06ba971c0a325c304ac0d452df805e43ea06ac00f01a94b760c48146a5b7003c00680d2a5b300cc03447b18d260b4a23fcd470f6211fa96bc1dd14f94b560c7819112b94b4e1d5833f0ee64b4638190d0a59f17f468452cd86e63d52965caa303ba2bf25b4c69b16d136260ee8e728fdf1fbc6c48c188dbf188436f4f3784f63cda964c3a505cd1eee0a487baa58f116c5e252c5a2aa1a348cf52c3898204341cc85448d2317cc34840ef893203ba960c58b254d4afe1e88b92a57b08ac1d687589f3f155483846df8d3a1b7a372c3b10dc93bb6007801d02851fbe5df8eed241a30643f78b409ddb18cc7768bf797ee187c7cf4bf797ee2bf271dc1151c7535d66ba8d70a09f0ebc827426d84da1de295dc3af23d627a295cc25f0c2a4ade2e3862c862b0d0418a4fe9879e3fa2395c72b180546961db91a4a56b415c3c146958d2a130416952b3858a0b92958c67104c5094e34e825282331a842a881190eed4abe374920ca55b0a8c6bcc3a91af14aae1d88d048aa7154c82c8772a5530d3c67f8c02a54f1634327447f889e122423f52a3805e029a950c3d9253f0eec1fd52058ab248120cec403033931fe1e48b928bd317a42d1419d809e067463f504fa09e1e0c94ec35107d14a6e1c383f4a3bb05848a04d119d3e3a8c2e18d10955b4a240b091dd15594a6612f92978b8e47ca94ac2010511494e13092358072483e2e081f4a3e700cc0fa51eb8e62203c8214553875e154c08d81a0a38f156408d9234a37f0f241f45057876e1564394901120ad469661590591a0934361e88d0ca29b1a748a6519f8b161a9a82bca4920ae1b8a020c041233d439e40687091805426e008801700d1094e2ac83b704a629227b9c26504c2394e01c91be9b4f00e401b82fa995b2e4c4c4c6b31829093e05291c7015106de1d3824e81db0a3c145805b1ee5029600a800d015101e69298989195a06dc03c80dd07720d9c05280cf87be033a052cda724a632b41b380ed01ba029484d8de09b4f47cc9294cad995a369a70bc3c11a4d033e88380cf00a607024a0d1eb00660bea03cc07912820d8c8d649419282369e8738bbe9a4f04b4729925e9283401c03c49339266146c28a8bd092672504289893280f301e40768aff131345bc1578bbe80f301e41b383b901da037457f920f1b4e262488380511c2e38124c4c0dd131202946934da781da0d9c9078a37129a03740a591a51ca901e65c980ed00f232b457f8bbf129a0abc6d34cad836e05e61dc90f280f332b403c83c121e606da03cc0ed00f2412c0db80ed07ae01e603c8acf16ee28344c8817919f52fde3128bf6847f08fc36f52758b8216f4180525ba3e20c02907caa505562bfa8f9c2ab1549075e0eb81d5051547ae17d8e1503e5445688a8250a3cf01447b951398db644e2317c5950c5d47160b8816b003d45266ec805f0511367636c8d9c9bb30a3c144824b8be2450a0dbc0ed049637640db836122dd035600680d4a2132e4c55281f9168106de0768dd922de06dc125836707b203748f541b781da06dc57f808d17f1) (ReplayFast.packedGroup 6 0x58406945e1885218642d48d7b0b821b6c1ce86d90716074c2f285a3002607cc13285a91af617040e986d90db617942d1801303ea07cc00c839d0a5e03c496c902b2265175e2d48d7b0b8201040e98bc31a8a175c2e885e50bd6360c6928611227d175e36d86d90b460064441861d1b1619cc6c185dd0c7e09ac13888331a4910a62d48d7b01f635dc0208c6708ea10a43ce85d71a8910a602486d9085610a42e885e109c61aec6c345d78db61fa462d8d830bca19143398d8a8b5320f46a282230432357c6928055227a16a22dac04908ea44822d4d3631b0d135e36d84d70c59105e013841689af19e46db42f18cf2314207dc19d01f64b9c29e852f09ae16a402085b5150a131426382f1194916d645d80fb8b5203ec020852f0a7a35ec0ce84d71b7e131454245a9833a03ec297853d09ae16a46bd8dbf0b6a1b4c6b345b58b6a01041788ca1193e1e4c39085d719761a748ad45d7806646ca2d4c53d0a5e135c0198041073a0e4c2eb85a90d9e36144f2916d198222ec4e0863d1a7522ee36788ba93cb01043cd878f193e329417888bb8daa35b2178c60905e222ec2e381c923f9270602a9197064203d46ec826691af0c1c271885a8c7b08646ac41ff9af616d448d8d31009e178c0e684030efa1e34325879911ae43b487885ed09c636f435f830703fe18f46c8491b8db217d462048d78db21aec35e84e3064643b469848bb80660bc40c5909b028506762e5819c907b010454646a581ea358a304c03d23a518166e186c31bad13f664891e31ab113ae6c8878c833b1b648f1819c861f37348f18ca283db07b469f4293979a18ec5f041ed84e2295207dca610b82109436d839d0db214dc1c983990a7a00cc8f880fb0392358c03680530eca0a4c00c85e703d907261ce838b0391067679186a481f717943044041a6ae00cc07d920f0082067499e8d92839303dc132419d81f6010421d8cd881f74d5c9b59357073a0e2c0ce807101ee337407d843d19b2314c2cf826481f74d5c07d805100aa014c0ce807101ee0e7400d838b039232ec8f88a6104c907266658cdd07260e7414486db0db214dc1cc853d03a607246388c610b82168c2f385e5067613f464084eb18f5072666e8393073a0a241c9853703921b6c36c83990a7a074c67285c10b46179c2f2833b09fa246c676419d872603ec028853700a6072402a801b26ae1b6c1ce86d90732074c032819d18d634a465b86051b2617042d182891a92179c137833b1b3e0c3c58488d7016a2792302c0fb00a64d5c65b80551a52014463580650a6e0e4c1cc860503920cf410d8309066222ec4e080b514e10676221819c8c0b4d5c297853d267a35842e683fd1079067607d839300a214dc029805526ae0e741cc853d0512067467285e70bca07b619d84fd072614dc0e48ccb18ae33b448d8ca8833b0e4c1ce80fb00a20154144806500361b6c36c81d30b4617040f68d4f209622da07dc03326ae0e741c580fb081216442cc81f326ce212c132933d0c0a364c21d8d7a81f700cc036839d0a8203ec9b6884b01ea021207dc03300de060c0369357073a0e2c1c983990a7a074c00f80fb26da212c07a936505aa4be4086818902b625046ec826504ce167c0ce8d29186e31ac6b98c99039a011c2009352833b10ec6198c671a4a351464a8d5f004601dc0e6826f042e06729b6d35726d742bc9b35369889610fc6c95367a6ce111421d8d8ea6cf35cc21f8d76a6af00cc02b806f25e6102c1ce854103a64d5c64380f5010a007c9b291b508ed4d961ce838b03de07d42e38264a6af4d5c8579346a6c71b2c3618d5f05e636129b0cdcf26bf1b0c6e6535d80ae46e29adc40b073a15041c581d3190e01bc0428265003e46d40f7535984e62aca9abc5e919c94d560e682d500de060c200839d0a8203d407b8c71187e0214023801f25f203ec6509353898e17122f4c1d30b8217a298ac6db0db2102c98a53518cca19646ab52e78d9e3612179c6d905e64b9a9a7c5ef1b254d3636d839d072617bc4ff82890c9d17a636d86d9081617a29a2c6db0a820e7c29b852f1b0e35cc2058690882f118c20b44eb861e13ac9a2534b87160e4c1fa86eaa47b1b6491e4d61888635829a4c4f708ed4d1e224844b1aed4d161388b0aa687112c67053419b661b2c6b2533f8886337299ec443089235ca99dc5f306094ce62c586baa1df09ac32747c78db61f1c6908d5f0bb245a48808d6b0ca243ba3e3c40b0db6150436c839f0a6e14bc0e987c70d22168c2f793390d96361a99cd1690d96373a99bcdc722d235fa3e3c5c70b961f1c2ec86d11a751f1e3e386d11b9135be36a86c91add16a62d585a91b0919362f182111936193452253358432013c1cb50cd848a4332977c047043209bc1cb476580aa4bba160c21f048a29143b282c0a667172480b42ed877a06a2083c2ed020d4cc621c845b0b6210ac0008416872f17641cb532f879a15940e2427d817a09f270ac0b509223852965c349237d16de2b783d9028d07a601485b703d1394e1798e5289c3014c01884e0a1db178c8764827904e316a5b8d2cb16e13c0e0ee83531e054cb61de92e4a65715b4900532980aa082a80bc55b202d4c9e1b39262a64b0eec832532387560ac431092310e5d4a7615883e6a49b0cfc1f3521f874a4a728eec36523b92dee10c8b7aa233)) (q (ReplayFast.packedGroup 6 0x13946ad40138432088c69040038ae61ba2000d0af0032000c020839d0716074c00085c10bd235cc01991f1241e02fc0608d9704ca116c0718d9b178610a400940e38db61b642f285a310fa19cc6d040c1800617a417886791b4102fe00180010bd2352400c86510cc60bc46cb4001800202fa009c47918d5000600080c108161b640e9819d0d9e1b246e48dd505e2004c2f9862881830004205801900821b6c1ce86d90726074c6dd8d7b0afe171c61f93150b46353c22e8d310bde36f41458271163500060608ce519b2000436781d3262a172c67740018032116c32f86190816120402086db0db2074c07185ef0b46172c00086cf1a75000600082190d9e3562000c5d90bde197c2d386db0c061f743c78f11000243bc1cb40e39a72355c34082191521030600c86550c721864240804103a600cc06080e30d024b1c2d380570caa18e4205839d07160e4c29780fb03920a3c633806325de34920e4c0f100f643ec034801f023e0fba07dc619073a0e2c1328c3308be091c57340e38032195431c861909023514340845b17f5030600c86550c3235ec22d86390032120402086811789006e02988428033006400d8619017e00cc02b92f301ea07249ad908b03e502fe0018cdc8037000c00d8d9705e219f46d0401b83a6102c2f4801b1af636ec2e393151a6200cc02b92f326aa07d200dc40b0db61b640e9801b0bde168c32285c70cee372a021d12b2699006e00d912b19a200e610c8cca803700e400d803326ba07ca01cc00303a635fc2e393632689006e20580410db615041cf85370a5e074c00d8039266e45a42e393150d221f1c6e782f326bd00e620586db0a820e7c29b852f03a6354c2e386910d92356a00dc01b1aa60bc433e8d5c80371f743c780410036371c2bf8c47004e1e2c27d830e8037010432d8a8b22560e741c583930516006c33e8c8704c9006e02081ec8033000c6c785e91b4a001c0018d8f0bd2369420586db0a820e7c29b852f03a6172c34882f32681004e36d9308800f1b3c6d74003800603ec41e80071b4a004c6d78d4b044608646b28d2d22f2436a009cd4b04460ff46b2400781f6000c2e084d70b82000c021883d01f6010436d839d0db20e4c297853d03a636a40038dab0bba184400985a30bce17ac6d98d2d003230ec91a8d4b051609c410b8d6508520ff48ea8c6d1b5e327426f847b147900660e685b10806105c3c687990dea1ac48764013802646c400180fb1b52001c6d586110bba010c2d8883d080601041ce838b0a5e14f413280191aca47547298c9d09be36bc265877d102613aa00ccd4b0b82004c0fa801b073a0e4c10b8d2d08520a3c4194007800603ec00386731b6d001e36d90f48007010c41e80410db61b640e98007007217042f280190b46004c8d881f5017e1914009839d071614bc328867304ca038c22d8d5d0006030464240e38ce6372a060c0f1249e40ac87d40bf8db619b43164039808600e422d845d017e36ec2bf8c3e817f001c021803908b6117405f80c10afe19bc62840c1808600e422d883d1aa6088c10c8d691a6a45e41fe8eeb0d86372205fc2f11b7607fc0264039808200e417880bf1b76353c3318bc4817f00e41788007073a0e2c02681ff010e0994019905d03e5013636d839d0726191406c85f1051100e600380390cde33e201cc04d0ca2010c41e8041085636ec6a78c3f000600e463840038b62012423a80e3094a02fc3db87b500061f843c787990e2e4cc40608587052a189a215c007009a1944021883d008216ac0ff842b08ea16d43cd879d0f1e1e8c3038413094a00ac071869b09f910ae2158c610446318c8bc83fd19021b0c63e41ff907a462c0ff803980720144078806c83ff30b410c8c28809b001c021883d009a07fc32885a900821b646a98d4f18c216c420b918b0f1a347c3cc821b21da350427183fd22e643720ffc04d008619442d48087000e20f407d804101ca1a1c0ff8a17044608643c887a3094e15cc3768ccb231617c4631864100660d849b241ff810e0e741c582651b76091c574404d800e19bc2e38007009a34fc6ae883d0082086410b8d6707fa18246df8605194207fc6e045a9809211d40708cc8885731c4630821918b9013636c918b189e21ec23a8c84800f20f4003804d0856371c6ab85a91b7a088c10c8d6b1a720ff48bc93608b5319e46e8442b8086010422d8bc688530144019852f01e243ec81592d8809b001c02182f11b8e116c6ab866317f5001e021804d08e6001c020842905e2217c6dd42f18db64ada003c043009a11cc02086db0db2074c32882f10b8e18d400388710c51001e02184730afe1b6c2e386350476001c41e842b08ba30b41118219185e30a41fe85f518961b0c626442b88e601045e14007987e353c072800685e303ec0218681009b11cc36d86d903a6170402688870b4501362e084730db617ac026862d08520e741c9828b05e110a622d865517cd0bc669a8d530cba09c4597404d8bd601041ce83931786116c22e804d1a6a354c1458271163901362bf82f080871b6c2d48d7b0b82010c6bf862d0cf2362a021c5a91af603ec6bb86db0086194432a90f51b05010e07d8d770bc2360c23985e11b06177407d84290b5235ec6bb80411786175c22f87ed18661e7c03d90f108563494021804d0bd636d465980f125b2) (ReplayFast.packedGroup 6 0x116c42741b183aa17649a38d2d08b621a203ac01900b600041ce838b04c206c403a85d50bb24d1c0e5845b15aa091468d891b19f9072e6d9891b1a5906c6000839d0716098400c8d0f12c6369203ac001073a0e2c1309347081219842d88001017e39ec22d8ad5048e30940d882ab043223dc67e8055005e01d403741b18002180c83b87dd00561e3c646841305ea130c31b40bf8cc216c401682452549016e0008da91a2636ec332802d0b72087c223805b036244043ee878f0e8202fc0f384c30a8506c62ea85d91dd6246c69a405b881236ec00086db0db2173c6e4805b0ba217642d181d51a69016e0008d130b7200b488089390fb900662048cf900021b6c1ce86d9071600640ea85eb1236168c30685bb224616942df86730cfe098450b858900b633646748001198e091456a845b08c625ba02dc05b039635dc6bf91250362117c61941cb88121b6436d81d50b46169448d84df1b5236bc6d986891b56000473d81cb080218442ed86f50fbe1f044b7d1251875137e21c84df060a365a26fc05b08b606c6000838b0a5e14f48b2912509be06c44b78245147b091c612496f80020e641c5830312de2b8486a8ab88b1300046a58d011aae354c6a28d591ab6072c016861108b610042ed86890b121e541cf82f31921285e00c8cf90c1a0e743398393051e01544194019a2c600624b1c24508b62ba200cccf912c6006466e49e5980a2cf431d8c16938b0a4c59040198a7a14dc2798001073a0e2c1c9860d0ce619e433f828b04c200644e28d2d1a7a34e421f847309ca2f2200cc53d0a6e13cc00c8d4b1aae10fc2398bc8938b27144f289e704e2295452c842714b5279e0008d17048a371a4f2c00104220a5473d8d1b09ca10fc58f49c5800227041088d171a3613941388aae9383291c52184271495258e29b853d247a43fc36c85e70d75251e01689398f1e1d0405f86a103cd1c6607b924e81bf037c38c401b8062006a48bc4911ff922f620483db045e0b24142880503360e246d3801f117a4a52488c3b70122495a38cc21f04861c62487c409013a3bfa09ec4090062007c04b813c917722ec4888351121d22ee1ab835d14c5221e20485c7189d220e5eb850317a10d361a682a907d921f61ad887b856a0fb243cc3a9259521c606592888f6f3b643db8ec890c7032c1ef908c90bf0e941a783e890ab0f7c49c48438ae2102a41fc3b703491ff605887fc907b0d8485b48139c563cdc7bd47fd93ce49b23f6c0a104bd1fa61eb91e88f9f1ff43bbc777043a087c1088f388eef1ddc10992428f8f062427c47b788f6382a3dac3bd20c91e8e12482431ecd1e760008e7b048a352a390c39d0e411e5e1b288068f270f740a3477da11e03e23bbcf2f042a3d2a106c3bb04191cbe1b2900287ef0ee41fb440b8196102a368c38706420a22365c45d08b637aa363c6cb0da23fcc3638f9a8da31b0c3688fa28d973e847fc86cb1fe11c8e75d930b1dad1c8600082608e2f3ebc7e2843d1fbd08362c3820d20051c06000839d0716098237fd03d037905360a686b1a01e2152348c7a90f9d18fe154872e820712142ba40fb820603ea31ec9470f9918be243844f20cd187600091a08c2f028407c426d858a09b2307c3510d3a0eac8388777101e0de469b4609890e4922303c70310a90fde1b083f68283341430f880b0f520502302c34b03f23cf22f8c36700e517a61d592388bc30ec481c87728bbb0eac8c145d785920d841ea83308b6b18947db45b3a0221dca2d4c2c5238d169e2b684f48b330f648f245919ec23c141248df48b0f0f5c86c44fd8aba15f227dc5b3219913ae1ef928489af14a41f7440b87be4062204c8790816102426b84eb1d72110c75e44eb90f210ec43c84d70816112476544d78b32164430544cba0b23112262c42b1855129e1528468894b156491788368857022c48b442987720fea20bc45f1d7d0e7e265841a863b0c748ba43978c2a185c147430f8b1618ba179c05522c90bc62d6860285af12ec84c920084b30ef4905423d877a30c210dc45d012907862d8841680eb03c40c4807501ee44ac02a916522f200bc27c81e1000a077c5438bcf0436087c72084c9098e3b8c3a48ebc843738e426484c71d461d2474b41ff9d96087c74c41df83be396c2748ed083c345e427c805522ca00042e6857f0e0209641fe820d0d0206745e98bcf218a077c76586591d9d077e27384e51cc106760ce8e3d098a390a0cec4c9098e3b0a03ac0f703fe01d48bc8189225603c486284f9033a3b2c3648ed0833b06747308d071c21067627286c910c6383203ac075031a0cbc0ff819d151906d626c922909b506760ce90631d5d067630782230d9a3a92081c21f033901d602a81d5005e062c8488135013207bc78781d500aa424404c807501e2061c70f8135031604bc0e481ff14ca258c52189c51502311439181031cba1b5472b41038e4e063c1d7883f098606d402281031d3a1b5474a410383c2077c0e58245047a1de408182d70dfe3ac43cb9009017e3aa20ffc0f7225607b60f68ed508863b220f6c44b087e3b2a0e6c55b0af507260e48e9d04423a520e4c21f043a3aba0cec0fb04423d2207dcf8f043a3d92071c5ad043e32fa060c0c1154617ec54440c18bfa18045ee40bf805a1062020c3b7207e20da009c0131a3e086c6a040199a92))) (q (q (ReplayFast.packedGroup 6 0xa3227bc18909ed2aae1d485570341298634b8a609517156c5458c389523084410f8f44951749cc87e4a898a96181e1d583510c0e41c2542c1cd0ab6433a4d6c9ad1bd6285e4b78a171bbd046616281189503090c6614a718a9644ea532d29107d1045e1d4811694c715b427b4a61821e405a13dc27b04e63cc2525c56522f5291e31c881304e609c47114a4381960a2251fcf2904323c020dbc80b101e1d6c3c481b706f60f9a51ec3af2551285e1228de093cf15942b58c069383429c1f649ad92de39fc1218e9e92df09241238e7292c739d474382111d290c561628314928f121c5a14939811a022c4b94413851e104c144472180020e74390825f0cde075a053c015001a029a48dc15506861acc1e890229037206c0dd479d802a00343ce48f78aae022c98c48bf9d6a1b247574887879a0a8c864917a90e70f7c3ff48698a92126c997485387be032c0e0484f8c4a1c0a3fac3df0c511fbe807846e8fb30a5c868479d8ade150406381c28b7b16f48414611877a15748fa83ef0b6e184462f4703875648c41f546f5845e42341449047110e097a361d00d1ff51a261d28559255118a62b787ff0812051a20cc72920220a0481886e0822f33fc08b425b84aa096c1d04027804e1062308c07b006e10222eed0190bb70e0c0d745d586e63a522e9c05d0861039e0738fff034517461d582b725fd171614085c51491173e1d589ad0e0617722ddc56d230916c633f860c8813102480d423d881208f22d2c4091b31076620481d8859b102416645a38812404a2c4c40921f1154e20491c48a8310246e244df881241d2259c4091ce111d620484b288bf102461841d78812075a209c409189d0e662048c1e8717102431443318812335a0b9c40902e50c2e20490908613102484942f588124902178c409199d0166204805885bf102487b42dd8812168a00fc409003d06c68558595081902fe37487ee809703d48d34043806a107a009d161066a081a003c0130096001c02186d90a6e14f43ec8d6e80d704140c38031117d010e89580138362012c0038cf900020e2c1c983990026010c03584e105f64cfc6638ccb19aa322421b82dd06660c2c67a406b87260e64198800100260e741c5933f268632a46688ccb19aa321c33e830904be01ac51f40438726001c02580130732010c270833114de32a4665830919a9010e003800107160e6417d8a65017e010a0e5c96909e906c6003934b19f102fe36c852f0a7a1a9c31b85c909b101d631b911109b1016e02d88531571016e312862116bd012e6728cf9000e012a026c03100a604140bf911f0285012e1c9838b07ea14dc29786eb0dda19fc2bd40438002010c6818d1905c23232021d0d705be0b8c6494039933a2d642a98bd4803317ac3204007800e00646724007807200640038cd100b6010c02b80750096062438c804c809700046658cc719da32a42d6804b0f9101d6003804300b6334429b853d12d201d405f8189269102fe1ce839300860a2c05f80570e3200046658c21198e315c17a80de817f015c8e440758cb619846e384490b3e360a01cd33f19a2016c01c8a8c80b7246c3648cf480934af43c1400799a2001c01a90610091013603a8ced19ca32ac6104049800e00d402482f3082501260d88019000e01d4026839d07260124135828b051227fc56e80bf048a36ec6cb8d350b5a199499a40498032001c03a85410b1206c401a804d00b6169426f81cb009209bc73b8aab048a365a024cd311a52199402484751a15072e85582f10bde1a040e589c51a71016e02d806b15aa33a4670845f1841169663b824515b916260d8801900ea01545468541843e084469844df9b4a36a469685ad0cc24bba0d8c019000e06c403a805700aa1504108839d07260144144853700a6013429e84df09ea28ec4e0826f18d506c667c8019000e06c40f645438b1610822a0cd311a52110469644dfa6d202fa209c52f0a7a1fd20d8c075006a01341ce86d9071614dc1c9852f0a7a46cc037857b19ca104c26f81b10512072c87184f720aa419437644df889634b2209c5370a7a45e427b908685e336946dd8663048a34c41ce839318e20a241378ab322fa1a020e5c68103960bc417a8ab3165e279c122847918ed0bd62a085370a5e14f41378c7885e302fc6d5935918d906c61ce839313fe1a04145805b0362072e9a886611b51016e29b839301e2016a0d8c06b15ce2acc1388dc71b56117c62340bf8f3a36a2035c00100d628f4689406b848a090c621404d80020e741c5825f20121c82003c01919ca001c67c806b009a36ac05f86db0d9e36bc2e18634817f000473d821f1aee00b411d87bf0e821f749a39168809b19bc05f86db009a164c31640bf80020e741c58d4280d7001c67c8001073a0e2c3328cd9088e02fc33788731a8601360d8804d081200bc1cc853d01e201ec870806a8363014402640bf99da01d42e984470b56199436d821f05e21f743a08a45047618d42e1894719dd01d60008cc680b701ac96e9104800f336400c800100b601d42e781b10396001c20481cb0cc2000436d86d908b6111c5e280bf10d21a0468c85a30bda1b0c68d41cb881200041ce838b04c21b6c36c8d0f1b4a091422d866315aa2b9c42784390d024d3c2d141b1881200041ce838b04c21b6c36c85d10b4606c46878da5048a) (ReplayFast.packedGroup 6 0x499a013c02b1dca009c10c8ea4804f025474180251d8a00ac77285ab01523bac2e38ea5008e3b446478eef0c2a01ac76e867101be38440138ded04ba18c2013c5ab18ca013c2ec874f0f3e10b43a5878f0a06009a06fc0951d063a940238ed100d61a9476e406b80563b942ec80251d8a16ac65f86650fb632f42df8dec808f02547418ea5006600ac77285d9004a3b140238e1113fe3bbc071804b0cb637b465e8edc808f0094762802b1dca16ac02387c900d502a604a8e8300563b942ec80251d8a16ac05486030fba1e3c0f08ded01be3b44071c02b1dca009476292f3190e03c476e8ea516f6384206fc0251d8a00ac77285d90b5602a430187dd0f1e07846f687db0b7e3a92054c02b1dca1984752402b80563a4406f80e31c8a475405440e3a39e179477791631da200cc07180e51dba012c3068e111d4a19ec8ab88271dd503968e785e51dde458c76880e300563a440128ec508e643c43cd878f082a116c22e8eeb0afe37b2054ceb523c602a2071c0251d8a10ec0f2402b804a3b140718e45005617ac6798bc51d0604146f680e51c2204f47528e111bda3b740128ec508ba090c40b87130f221114080413d90623bac7528249004a3b14231802b102e1c543a2912303d23bca072c1051bda00947628cf3178a3a0c2dc80550bd6038c722918b1d4a3bbc0728edd10623bac23187c10fca1e54891839f1de5039612180251d8a039432e884702ad041602a802f109604140788dee820b384402a8edd020a04f40abd0ad1da104f67308045004a3b146798bc51d0616e42f58641060e038c72284250872077c0ab4105805e00947628cf3178a3a0c2f5864100aa038c72290bd1d6a47b476884391d4a08748d440e38bd607540128cf319ea038c27180550c8200c421a883307b6077c0828187003631d4193801f00b2406411a85330a5214d41d08085034e04f417b90b481c70bcc2708055106617ac32083db237a0cd401881d500aa17ac32082cf003e20cc6798bc51d0600947628def018a0b440fd8425087613e45438b5503ba2b5a054c6d31de5009601280a91dca00fc13c40df812a3a0a054c02509aa1b3c7794025804a3a92014d12b1d2100960f180df1c2202a47228029004a3a44772803503ce1d043ee87e31da2038c0258edc83cf087c64587bf231a37b206fd0af1d06009474880a91dca391401480df04d609cc8728eee81bf00d406f81e71bd907ee8958ed081bf037c33090611dd5079e01a80251d22087c8048eeb0cc213ec12287430ece0afc06e8dee83cb458c76840a98152078e8578e82815302543928e90812b3a94012c0251da2025476291631dca16b4108917f0b3e3bbc77582710cb609140548e1118ca1d2c3a687e10e821d9c8a584fb03c60af42aa80290c1d02a60128ed1012a3b1401a85430609025604a8e1103ca3b7407a80a883cb025470880251da207944ff8eee83cb025470882110bbe19740f2821b1bda00bc078918f183e3b920f2c0251da2015c22381e681530254708802d004a3b4410891d122fe3b9477780a90f7e1d043ee844922d102a611d8243015237b204ac0251da2015c04a8ded005e079406e806c83cb0094768805703ca3b745bd81e7a15a3b920f2c0951bda011c13780b1081e00947688057042207dc8bf871901ee3bbc146912f11b61d2c3a08a4504762374055841111be32d423b4095808e0094768821123861cfc325912f00d745fc7774025804a01ac21d8ec480d70a0c04a4025812a178c027821103b6009476e81fd00d63b142cf832b1dd6098c6f68a1703ca232c39f864b225e07ec77782a70cea2b6a035c0251dba07f4212821117ce01ac75a818900e1025677285ad0c92323c2f1821119e2079c64582750e7e1d14330864b0f321e547758c6521e243b42cf85671d8a0254432846108ae251c25b87068c933b942f18211088210f476e8ec503fa079c01a806d1916014439f8e110c96326a0f3cee5088637b42d685e3042216fc39f878d0fb6180c32886611dd6167c762802d148a21940f3823b09861a7c8968ef28b7f192c8a28c651c2100962f182111cee38440128ee50b5a32fc32687db228a37b2012c2111cee384402880251bda00bc8a280f10e7e266c8c88ec4804b08443a88eef0bc6013c0ed8087048616fc012873f0c9607ec135864904c62b6c3398ef6804b00942f284fb23ae3bac779866d0fad16fe2f1864d1dca1794108821b1d8a16fc89a464d8cca09d20fec5e3042203dc07a8ded1c22090c0128c9b0c9a1d2c762874105061efc772406b80d646a4722406b8bc6013c035874b0f3607f446b90ec983f458c5f3805300d92f9e1088bdd89f2077c5434bd38daa3ad25e8c3650d7d176e0e181c10a52176a0bfc011001a05fa488c033239509d610f82748deb104425240fb81f639ea168c3db070a0b3c16882f50de91e8e3d18df684b730748c040018002096a41ec55712210e7e015839e84fb0a6c13e42e387aa20f20f4c2e303d112ce1c784b2978b00048d145c18b8247ca5afc3db25d1093e6be824e8dbf0eb436f447d8ace11f23bfc3b50efd0bbe00082ee89670e742594b43859e056c8864a47948e38dc1378f46965f0cf469b4b09850613723f6c3c30fd91ff63fe8b08963f155c98c4b1b867e0b149644b099c06383c1388e0495cf0ebc4f44ae18ce2)) (q (ReplayFast.packedGroup 6 0x377408a8b6e86ef1c741bb856b16562e0c1e98d2a86ef45ec80a8b0a81bf037c3914375920e26dc60b91a517e9024e30f849d054e024c334837706ea40723a6d00114911d2e31489070e962ef43a6840301ae1b9c51a871d1c251d36314874d146a47dc1eb8087120e305c5fa8c050aaa187c2b580b51256351c57d87a5045e1ebc0768639128d1d364838a3501ae03644f28e0f0e3b02cc05a8b2a8e37478486087a081d702cc075871b0e3a40343d389b122f51d2e31482f71779124e31d80b709251d0e2ac8c028e83354459e473f856a2a8239ec3c916151ce61e58b3c8e4b03644f28ef08e33245c602471585462cf2389cb8d0d7e1c3e4c480248e0f415c3e680a88de733ec6158ae28de330149408afa8d970a7c55046a589223012348d071157d128e251849b17e50e060548c0484ef09dc1c0466d868e3632314c6291829193603c8b6d0d3a304c57b862105663442325d0711301192682b87cc8c5314644a445eb8d3a2d722ecd0711605025634e8094849f0f048fa855d19be04dc2048db1049e1612204c3dd081201ec3ff45278ad618ec05e846f2142251a0f7c729202207ba203c78110060fa43698a7083df05041db85590502068c68280fd00461c3a01ec1ef241200f2202c21b01d9100e373825888030bcc97041418282100443383a9080615340c78407080a21fc29385d90805149e3bd84578e4e1f2c4018a49231215d2200c52708ae20d462484008a4f17ac2014457880615940a0854d031e101c20283b70a4e1dac22b8731101a1f340d18575231221fa30ec3a902aa15a440d461587964ab226fc11506ae40ca0a0c14109be2242308d0351635137e26f882e8c1f1a440574603835a0e0c94244df89be17ae28c85171045137e26f85111115137e62a8867035a0e8c097854b080e10142f581910aca0f3426f877b02921e0497a818c8bd706b41c185eb250a20d22f5c5091119164e0d69279070a0e0c04e80970b25178e8da925f0727019417941e383c64a1c095811f09f901fe2b884bb0abe06540e190190bba05cc1c9807e8bbf0f0c82041e382c64a1494381e3071a0e0c06383ef118a0bca2edc3ff052e4b422ecc563110916ae260816d024a386a2c9d11909fa0afc0e045438bb613f606380c3003d13ee1ef82bd0381131623483dd0abe070480c816b0a6a0bcc20b846088d3031c941446183fa454a0eac3d903aa3872201c89102830504200c88d0a1621da0a0c40310ce15b4200887f08c215748fb84fd0af6021c24085ab10ee05041d888610a3640ac412446189f621fc23484610b2511a6200887f0a861b9c23484fb098a1186230882e898b207c4168401080a13122a1cec724aa010a27dc87f0a8613ec2c9454390fe150c24c848910dd150e43f85430902207c2e5c6e70b0116fe357858c8b571b9c4494593889a2d4c88f86e70b262222201c40310fd166e808872905022984810458d8ada44a2232c0070a8910ae21784310b16003421044038856163423288771126100c88f850b1119100e24084a9104220d444283cd080510ae43b851b0b1a15bc0e684650b56172c412848110ee10ac2df850b1056425c2cd45cb8ade206428d850b102a20742dfd28702c644a425d85ada67613d22d5c4a911250c261e1845501360fbc05183088b47107c869800d237116362c6888a8b37207442b892b1101164e2898874880702d4201458d8a2621da2c4c58d0819154e81c83fe8a87125c24e881888cb1004202861f0aaa0eac682880b0f5213ec2324541801e108227dc49709f51186200840508c113ee243886e89c31b9c94f442b8802101411385570855100e20184050ad6428c0de44df8322101c20285270e7a06ea26ec13b202d135e3c0835d173513562ae857a894b0aec23ac5550c3e1c0a239c69b138511a62ac85551051118e30f883688c3187c252445f877243aa22ed07f14e1116e3d98ae688af10142038768886b06f439c871f01d110b61e180a1208d105e1798efb010903966fe87a281bf037c0724415823e0bca204c56f07fb0b340a343e1874e4a721cfc5750aca14445174399853208ac6a6875d0efd0e2e0bf91b2866308d4042432b878606ba193c0cb05190c2e078924e83a7074c3ce430983a61fd2182c1d30c510bde0e9861085eb074c45e42f383a6243a174c1d3081108f60e9823c85bb074c2d142d183a61622166c1d30aa50afe0e98540857b074c26f427583a611d2134c1d308bd09260e9838a8437074c198417383a605ca10ac1d3061507f60e9830883f7074c17a41e983a60e6202cc1d300b1079e0e982dc803f074c00f41e59e1a3cd410a8f7083c706a40d5838303ab14a40a341d3908a166c2c981d503a6182c74641e18ae645ba0d3c6f11ef1055e3758c38827b0774174410587c20b32080c7ef08d103963658de281c709a40d440df8e461b2c20b40a98a96245a04ac3510bd101ae2a58702807b314c01e84dc809f1a1430a86868057015401985cb0c39009e07e80450de500960158ee5004a3b1422480268053135c0a340279d4a013c013802b1dca00a45ee91b317a5009e0158ee5004e3a0c10f8ea4804f00a40138e9100563b9401280331d4a088c75a83fd23660bcc0ef84dd033a13e45e7404f80563b940128ec5005e00c40198ded1c8a3a0c2638a808053009c0144047859e) (ReplayFast.packedGroup 6 0x7c05180848e7f02d4598434184620d0239ec23303cd1b9683786e48e0f02f4383472d8e5a1ce628b88fa8e6712b4342472d8ae61bb4393c573095a193476f47258792280a391c8a10916228a38fc51714291c663768ef48e2b1a745b545ad82c615c42d6911a8e270f3490f47078aca1cca1b6c36d1d6d1bde34e869b16991bce461860111f51b2e3658cb48de314ac8dd46cba4521f9a352c51111651a4616f80848c9b127c248849b1785192e29680848c9314445f745d98136127228cc7d50f12487a24ec1670939028e04d80a289f7144428c894489af10342ce85950d790af62b883df2032051c0b682bc8943015c27c449d82ba007a22fc63b12790d0604d80850a5a0caa08cc341023111764b49128863b0c74184821b05150e0600b800d02850b8652580b30fd50ae649f8c148147028c00f40e78a9a15244cf400981ce241c170800901ce241c22e838107ae138460b82b91541117607389070e7e2ef2004c90701ce0024170cafb05562a8213ac3d7038b1ba48424009982a0b840e28009120e0e0492e83bb180a1c1c13a438181ce241c3658b3c85c33054004871f038b039c4838bbd056a2a744838bbd038a152c12793170d4a15d42ec87ca838b241c0e28c15136e152c38c87cd0e5230ac5fa42758a9626a4325907f122d07160738907038a0abc5de41c58012071457d802987be08bc1e184a3005213ec15e82bf194e4062014c159023e00a20e2c0e7120e1c545de40e7838a039c13a86e71d4d09d660b8275076e241c5fa92cf154109d64db81c501ce00249388c5508bd039e0e28009120e2ef40738275049e0b8213ac4b509ae0b82073cbbd0012071407389070702093c4db92710de6425c13a85eb13850e062508141136d039e4838bbd01ce1ce4170cd7917e9039e5de81c5001226dc48382e1146a039c807874085c349c439c856f096a0b8413a85eb0bd202541a48b4485c306b493c82778706449a13ac5510aaa2faa075c49d01d507160e283e304ed071660a8bbd0756241c2a58275262e093c35281c484eb2ef44838381001209d44db82e10de109d6250854b04ea425c38c845d0bd72dbc3508c0c85c3152c4db8c05122e1f343ea87292022415c3c4828114e20efc1f682e116dd0e0660a8bbd120e1d043c387ab070112c61e5873c89470f0c97144a1980a2bec4958bf484ef00244838277177a128403c8b6d09462bdc258914d136912c63da87128947128400483bb0e4d128600484a10946241c2a583d720961c643e687292022192c67d869089470f5c62a904b08bf117c25844a18942002448385eb0d4a0eec92e84a3262e152c37b86490ae9128e92e822f07760f5c95090651d3619f4251885120f117ae92e83bb07ae096423f87b50962128c74d849b0bd5128e11786770cfa3bf4130858b03e9128600489070946304c326807916da1a741dd84b1136a415c82187f1101a1c24524808720f218645eb84a1091d12c662a872489474abc48384a309611bde2a5895b2112192a258c63309623b5c37b8bf30c4a2be238ec54b0aea41fc1ff43998e52402a13bc009120e1c741cc82770e5a1c8c59d8bf1136a28c41e983b71aea3002391c9070e462fd2396c009120e315438f807916d21c9631b8ea28e3f315498042778012241c392827700f22fc44da92bb16d909de483827701561c7c6f0427787b20eec950906520962fd4666849b1d3619dc7508b3d136e2e445b783b7011630ac3a683cf058a1c2413b47258e4a0022393d0650e251c9662a83d9209618dc22f8ea28e47126c51a89b7167a022c059874c8e3f1c7c046808b12e11c7e5718089133d0e665d289071772126c58983990e3e263a1ccc399159a425c5d9439987322eaa38fc08b0e9a02dc5d5470b8aca1c2c525471d8dd21c9237bc6330dee3b5a37dc12d03191bde30f862115c511fe09580a305d903be05a856b08fd00264a480ef0012241c379cbf51b5a2bea26bc3c917210c2636c90b881df0024077824f120e28d418484d68c53043400f45d9861228d21bac0b5091210d2184d00d1ae23012127c3cd146903be0778009120e18a40a0873f136e2fd460d82268283157418440ef8012241c31480ef02821bcc39687290f521e0c1278d511645093e30a8b2b1a9a2aba0a0c629001203bc483824f06ea0a8c2ec82a31b5a277c0808aea804f050401345c582821712358c1410ded002e0a0800a8cd3050437d424f81de2fd448385551b5a25c455783cb054602541278abe81df03bc5fa8907044e1ca43c1861506ba21ec52d45d9943a04045f1437586ea0eac4f68b2b1ae20d7435840ef920e2cf40778bf488bf1a6c60640ef9aa21e1438f82a301de146c4cc40ef88aa021c0778bda86eb0f341e589ec812702dc31d8092801325243a58009177903a61eb83bb045e451c80140e7967a11bc6024009936e18a41ba86e701ce00249028b5d0772482a004c3750c5226dc07389071856022c396871f001228d460280b5091203a2004c90718561cb43d4808b07ae1b9c2b7929f241602ac1dc845f022a37744c2800888bf2d8c6a68abe81cf039c5fa4377a01a11bc5f140e78dce241c615808b0e4e1cc4806880f08be28d41bb83b70ab20fdc2ec80b315420a7c073445f920e022c37381970ade0f6462f85b7253e02ac6108d81001e02046be845f0d52))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc49840ed8b0603b496d874c84a7024412945d182e61f4219fc5550ba101261e5833f058a012404145c5804a1b143648ee2894b24c4485861511310a9e2e980ee83b7131c71c40ef8bde44ac146402186b62462000c94d127612944a780010c66187c4908e9f055a2462000c93b129e000401080eb85ee2432010c02103b50006000861f0aaa008407791f7010e249444c82a701d503be48591a5112a149c44b400181de243417b800081df008411783d70c3e155444c91a5121647dc0438899036603b449e863901dd076e44c91a51215008649d894f2442008430f890b124a118c405893d0fe6121c31d86670bf624da010d2210003400c19e822f07ae187c01083bb12160edc23182eb1012021c3b890790f32097c49681db00021a7482d420d841a160a07ec0fd0b89211619e8b9a8ba30a5c1e5884e894f1a5c26e44a58ba22534498893b129e0eac682880f0f12129c49284a5079a24342338141113236b449044a58aaa12949918899244224822e8c94d126224ec485894f08c6469440788990f12129c4928467121a174448c48318a062e8a262c235003d09a623484c5018609a423081fd070a027417982cd244d1f461e180a110621f4215dc2bb11c50d861b091668e0f12143834835846a1e723e8d11717b206a4294812509fa1f42418c0a10786445c19581a908d214bc09282df1a4520be1ac887a905b1acc53a482b819605aa3e8c85b038505ae1ee9019038214a40b5464390b6387210dc0cb2292214a0b5c469098a05ac17987d1006206aa074cd9d0435017e429840b0a6e032c1ef81970b0e4234074805f0c86450a414c8ff15d24a045f4424d83ba093209ec357075a04f2413c7cd0fe1205e15783a710d11e761ed90ea8c57226c04888aa8b8f1e7445143098a92205c315424987b606541e1822f0142411c2e383090492086c5e541278272049c412c0c50192007a216c3db032a0f0c11780a1085a0c242e384129047256426589da8f831f044c9482186e63adc356c8bb06a61ab240ec2ad1d3d1fb6117881d0fd9207e1de932d22060bca40ec0a10f31115e1db854908ad206e8038986815b03e401780ac9033024422784850d571a74355427f879e07e413f4817890a28a240ac56315e10bf6622809105f91a1e14a8d88809f013c34347ed877a02843f6921b05d9204e4938e8c809f216402745258a9214923ffc3ff11a91fd604689508f670ffc4f141038ac61ecc081462b8fb615d213dc62b1b2909be137827b1c4e09c471047f18ac6040a137cf691e8609bc71a47a3924a24f4237890c8e4f1cfc39340a385be028a331c199258518761e8861c88030044200438b83120e2a081c54902050aee3d180dd0575195e331865689bf0ebc26f46fb86ce1bea392c3cd0e491fbe00180088617014418540d181ba03423ccd003045e0f5c1c483bb0f311fae1a891da836f0e9c0db47e5875229923f1c3cd103501360c3804c85eb0efc17a42c18cc20b023f0c3cb079a27c23eec64d260d1d461a387508fb7158c51447d981423552035c3cb00d51f5e1df837107311c1e1e987068f972c9c6d68ab48a4b1c741ff86250a4a419a3e4c4cb17511f066228ad280d70a5c312806a8f7f09bc79f4751875246fa325c75111e9020e1d387d880ff15c425d807f0106031c07984608bb70eac2ed45ab83f603e203fc55f0ae201fc04e85dc82e715c42d5864b013a025c27e81730385192e2b885ab0f7e150c0b984fd0c951efe1e0813703511e9630f8b008f471e8c58b82b315511e8e153829915a11e7e978930d16311e7626588ce8c9740641c7864b0bb91d4658c8ad324d22ea239ecdad15890aee15d88d3055e2aca396c6c91d3906061d88180880b163c2cb822f080a3bf2177c2ef02f1000e00187388e4f239445a80bd12010e66808921707311c8652388128007000c39344bf8d6e1ae439e431d897e13e210bc2df04bd000e10b831d0e5a1cbc001431d8e5a085c068800324ba31241eb822f077615cc18e92db21be1d34076879d05a6163c82f840583ea19bc130431d8b0646bc2c340038e5a085c1eb822f077615cc0688405200605d48038003062e4b6c86f87210e9a443c18e80ed004a18ac33b86731ee619343a843178b06161c18b879c880b1cb410b80d107ae08bc1dd857320061e8c374879f05de367466d840521611e8e10b872d045e0af4102879f86de400a3cec79d0c861ba23cec3d7045e0eec89c83a10c8a19bc38040d18042034430c885c8f3702dc4e3479985de097a39ec31b0e791e4696081f48f1f0e5408682de842f1cb43c7821689230dbc1fa42178ae612b410b42e18b1e41a210bc72d00e231241dd90651b46099c04382170922127c3c88a15163a0a7c17042179b463a6c7058e8b04de297c10b821104323ab473d8ed506ce48d23c8c491093e2a0a3c7c0d7189201c225fc4bf0d791e3611880848ef700d401884d88ed7014c02b92008c5b09942e3862c8ecf44ac4b483368ebb072c378404782de011a3a8cedb1da91cfe3a880b30e7d1d4651480b713e11d3e92982648e9b08bc1dd921d20f11d1e29a92008d2b162c85d453f8a7e1a52329c6530cae3f6432d8fe08caf195c3308fda8d0b06643a3464f9286098a027c685009e193a3a5c0b71445171e13285c704bd1d0600383a08d2b14f434a83a08147) (ReplayFast.packedGroup 6 0x9443f7931306ce1f54073931707ea0e341e38a35136e309c39a87cd037606f42ba81490162120407c818d00ca026416e4251800601ac9898afb10ce26dc2658bf4800701ac1cc931306ce15240d081e106ee0f4c00185e30e0e159498989af08ae14448068bff037604d468e400383c206841bb825100061524383839e84a3000c0d081e106ee1524383870b119e06842a481e106ee1c2c989925f010e000c09683d303220d9c1dc822b0ffe0ed43128250873f152438585c686ef4c4c1b383b9073e178c825838d14520ddc3f8439f800621a4001931318aa0e7c3e690110f650e7e2a4839f09361a921ccc06b26260d9c0d0887b07a615941dc83990bc6412c1c68649026a06340a481bb0e6a309c4ca4399a626068443d806b00060e644d288ff0aca45ec39a872925162ba21cccc550c910bf603382fc86ef1f34613895e858728a431d8a3884a3200c40587790eb60b0c8ac825080d711cc0d081e106ee21bc989806b0a921c1c442406b8796002403589df183a256c1cc87f1144921be23981a106ee078450585490e0e2eaa1bbc4730342078450e8ba507a621bc4cf83a906ee101a437d313165214445f5486993c6132c4af447388e6068443485490e0e145c5e6486988e621a40d083d30756101c806846f0a2e2f0a434c54b08e62ea40d0870710dd1f5660e87ee8e17126c385447383c20684434847310f622241e5851712aa0c241ccc3bf07561f343ea8b2f0731222603589e290f707845104473a6262ca498985e30a960f2c00188d908e601ac43d447388e6286a442c51717912206115829524b121fe09a8db890f714444ee4877926a03e243acd1d1ff521be28b8b9690d307845084867a0960e341b383b91a4d068628b8b2081fb011407e81a08bef02d4706459786c605a435c83370bee13e2009c36502c241948ee83850025158e37484288a0f165c8cf41e1a626158c0f08c490a0d07862b181e116a121769158e008ac7078498992470a2e2e7a165c509059514b631d8bb083c3078442e8b0683c321740f093130a5a2d9c2b1829d14d914b6296850796de141c5ac452d83c6261a051c5df17b2128c08f852d0145158e2b1854d07964c3c2428b6090bb078442e931310b21e44432c6bf004a2c3c3598b3c90c30d1c587485d83c24c4c3c883e30ae61bb4753829d0a122a8242dcafb0d662b2242cc3dd05920d8c55647cb892a265a3bfd02b24be027404b877e8f23019c3c841e183c223940f0876f0f95215e284800890a3145c2888bd4909f00bc88946c1852e2342354c0d50d8107860f086a90edf14243f746a987c64c0c1d583cb07d61e0c80887ff11fd078615183e303c10eb601886a885b315641d68091108e0ffc401880d0ef21c2416c423f858a0eb43c1823f0ede4aca423c625012244541ff4839877a249a11fc7810f061de4808823e8c53019c0c586288faf0f342ac9322817702ec02281ee87fb0f741fe45ad93c216b44fd4635801e20e2148c5c3052218d23e8cb691f411ee660c82b715490ae60c182b88f47162c82e8efc8f234a1c8da84fc8eff0afc2958529028e070c1c680c709fa0b74086470f8976122237fc0ef21551bf6062928e8d070b3c09192268cdb08ac3bc466b8a262e72333c2a9052e29721f0c2ad07c118768fd8b408573143c15c45e5879219b22d6c1dd1399168635f870f1725150e2b4856b180102e605d80b91659073e1a881ce894b17ec246866a8677454419d44898b5a4a1a230c7910d0110d6105833a885f08bc12d42bd86c60af21bfc22f06fd028e05084fd0a86057c0514419825606aa1f0c1dd1e150dfe43883df04350bf6032801e857b0b2470b42538236094a159c35107c104860908131003d094e34f8b1a83fb0d2461a41eb959e02444c841d1869218720e7c35b14d5068e0e781d10ef104ee15983b51a1103ae0f5801e819b113c2aa8625055e02346a691d90f5a0dfc28f877e811f12ec2ad856f0f7221cc06682bd03fa3454230404f86aa4942010c67701590006000894d0042013c04786e72419023e49d808f07761b9c950929f071e242c3d185570e6a0edc39490110346021c9088264811f1b9c910929f078e47dc04382f701d62264393893d091215ac21a404f80422534000893b009e100c373920b07722484485892d0c4a094a027c93b009e04ec075808e827706cc04791f7127a1c9c043813b1242249444c84890ad60f1c14c86fe811f2484492889912160ecc312808e82771b9c842408f84560a6417e404f8dce12a4027808f0d061794953860a811f21642d04021929a10bc0478931004224ea08ed2b51735008608e8899127a008448681411216089c394878310fa2462010c7c5201a1e04010411d88ce4884486890b079a413c49683bf20ae1e0c010c0211735023e49d808f126103fe1db8418811f2534217808f124a15541e58899094a0a8c2ae83c308e602541f78945027624b2047c94d085e488448589250796023c0438021163d023e1e5904f125a00841df904f031e0eac52b80410fca2c7c1f486190d32023c3c182650e521f5c1148aab060e1d6407f82c70dfa04722c1c33d008110be4a68583127624c4490842f1b5a2262217c93b1262199c49042a7854e10ba333c6250aaa119c48683cd0e060aa448c45d38782337c09282f3035d160e49d89251242)) (q (ReplayFast.packedGroup 6 0x1241bf845b0a9a060c5cf8a1907520f342b28a890a222d643e083bf22761b4c08e40498a2e12140248517189214245ed40498a2e0124242ca1916422f342458bc68093145c0018049173e2c845e38bcd079613fa22dc00305e2131220cc36305e9105e1d2829d2489096e842838f04b5101e1b184b287cb0ed442343b3879a0f921cfc551246d007600a801c807b4bf401e4399879e22021a6c39f10550c7e27d893285cb307415e42cb90e221620f0c5650a8506860d08b048373060c98940af863e12fa00ec01d082d01261bf81e08007000c057804910a2315420c854b03722b742b284950aea1f3480890710ac106e628b8ad4815331544b940038372145c00182cb0aca23ec326927e800706e4057885118aa000c17288a112fe49ac40687ab0152265a172c54b03720b2c2b280af10a2315400182e50f9a4044838898685cb15d424f872281cb039473d41b985960d341d9854d015e159442880030a2e121401e83990e6a1f342ba848120861a74404880d22e21dc4384810f263e021c07c80b1037206f40a4837907a2063419e836505ca0774537439987661ca4808931f12de1b8a1a6c0af10a23154262430981ea4702165c0490a2e2862161c387240d066616189f082070d540ee85fd1e2a47e47cb40af83322b4c0cc810305960d34184856507321524203808d093615d43e687a70a12145c0048cb5081e02bc5cb430982060d34165819900922814457808d0a12002465a840f140e183c18444078596066447a439983322ea2165c19902060d340979153013a1b2c165434d83322e620fecc970b861a9a0ccc52507320d342b281fd0a92101c0cc845a880f15241cc834d03fa101a292c399069a0f340fe8003119a2ae490f8781201a35c456f445b8fe215d424d88ce880f000c4638e1515750e661a681fd02062a2400183ab079a14442038abd201a3fec0a4863d0a122afa1c9c14507250d3622d81fd83fa15941cc8549069a000c29287130c921e1a292c81711d50d361cc810303fa15941e683ff0a4a1c744018481201a06f405880f900ca10520fec3990092000c0fe83ff101a203c3d587890fe20d344e3463d825e12ec0d69153031a0e1404b80650c51184617283790c7d07f61ff880d0f5607f21ccc3990206180c001804914422a242888b5a8c0704bc65a915300761b2a2f5cbe9016a23fa28cc6110a3114961e685248ae740141594519879249321ccc5190092040c09791530732000c1e6812f0a4a2a245b0452587fe18944018cc5201a0cf443a4519800615cc28486ed0c6e17ac77a4399810e28841ff862510161ea46588a28828b056c3414103828a0e645d48103176113fe28c87f089a7134c4c3448b8a921c1a20cc54b0006106424588230c7a1fc2245c51714251066245895283fb27d43f889f6828b05140fe84850f4a0f3428b8419178d1216001851716b107f60a281fd0a9226920fec1fd0aca26540cc85750fe21f2a0a2c0490a9612140a2448b93aa132c4fa44858fb613fc2ba871f090a122c50944ff8f9a1a944f144d383ba25aa22dc04913c506661e68518828b01244af40cd828a06642694049819a142400480490fba180c34f84ff102a116c4b944ff89fe022429288288d3f033439c45b3975224ac5d8445b8a9a000c46a8ae9158a116c2ba456180062b1227fc973135e24ac4d244eb889e1aaa066c50900921c3c2c98003136e033457d8bf51032301216cc22b031e0b6220cc351186903360f0884316dd012602480cd120a2bd45ff892b17dd033602480cd08323124275864a8833012427f8008819b01241d580cd00124a142758175078e078420c92f107d616cc3c1441987c61062066c3e30092000c2b98561096e033431b86ed0d3e3bd220cc8e526064b4c47640cd8fba000c4758ac516ce03345b040498092078c980439f8816214c06585290a6a057c0ac82f3082e106400f4049873e14440248af525022ffa024c5110092241231dc355134501260248175260101261cf84570a220124624930080932edc0f0818f16722bd40248b8a873f14444d941fd8006261a07ec6b31315000e16a800301fa4c4c428839f1652257c989885103fa21fc31d80fd073e132c2848a1c83fb18ec3d980fd073e07f231dc0fd0c7517be154896a81fb4c4c4288b2901fa131628b899c81fb1ecc1d4854d079a0b5498988510aca130c0c186c3067a2e6c26287810bde03f23d9d31310a22ca492e8993262649743e487b28f83200c406900d0e121f023eac72901f91b0e2a583ab079a159416a9313026a130c0c190b30d2e1b842f7880301fa1b0a2f7d313026a1ca43988783101e2e6c538833d0bdd1f060dd80fda01a06440de81a301f91ece28b8aca8f4b145c56e470b8f4a2ba2352c729188a28820fec725140607f451042fb82420bea324c7ab0fba15d231dc39f13c517be34b90b28bc71dec03645c78fea255c4ec44c587561f8a1bbd08106ee450a259c2c902ca0484239c19b10690e7e989839f08af214c0af815910e2032c1ef806705a10e7e1ef9313250a215a1ccc7c117510dde2fa84f8863b19041464303a15245aa16ec1f3060503a61ef8197045e336c1df80e910c50b462628dd880d3015403440e7a10e039c1464251863a13d2073c28920be41742f784b280d70b440d440038a12000c03583b903c2) (ReplayFast.packedGroup 6 0x142c5ea41e9805207a400442d380062b043b98af284ef279c69741e9a50e07a494240a584ee1574014800905a609dc01480090ada0b9c31b855d0afa447433f80ed0f8615740148009223a062c3d080a510950b9e173827686eb0d0462c8f970d9a3fba1a0c6970d8a31643698f9885cf15740148009095e4472169c7e7097632d43bd922884ef00a4004860300bb000c02e4257800619ac5da423f800618dc3e841d7886613e20e7c003159e4b5c5a7413b800616b2083c003039e2d3c1aa8a7c8207000c5ef40ed80f211fc014800918920f0c0ca813b045e0f5c3da920d0e9a026c24e80ed03ae101433790550e02098408181070741075e1eb853f20be1ba482a8a62827701e40148009027615b42ae911d0afa1b9c25741678d361a74534413b80f211fc09d81d70f6a0b8403681671c8e44c43994167800e01e401480091892075c3da851702760b8410783c3032a005c3d881671c8e0fc41d080d7226212b434082571b45059e23f87b505c207d41e191e9071e057e0af816683af000c23e416780061f3c552413b80f211fc01480091892040c08f8167027506de90e919c82cf00a400481670941057e33c874e8277007c06b83408207128c1e183ef035217643784079878601e40d68029001215b42ae857d02060fbc88e867f0c6e062c3e1410380f2157401480090ada49ba03cc003078606b402ec63716d21c62024c0031ef900a6001802924e201e42818276805301740af8049080600a408188eb14da2d845ba8ac50bfa04ea081c05d02be01241de83d72406047c09591f70806065411787b503ae417c1698740809300a4081804911d61cf45b04049820600a4024410380ba057c0148141212e2d4424983cd11d615a422a808716c20dd45b3404991ce2d245a5892b156d00a60148c5500ba057c901810f05ee01241d8869d0a062e2c51782c506860b9c48d404998aa100c39783650c6e1a742818c111536040c57a40298aea01740af85650b661a741a885eb0052425c93c8049224a21ca024c7251406278c157823e80531a741a884e30d7e18dc0248029036e0b1435983c90a06374c57a87eb17dd06de56481b7170117ae28588fa8b67159427185750d7e15a41a883a5004a13a43f145758aca057c25a8575212e16cc45a8a2113c624ac51445b3879a0d443038b9b0aaa1e042f5900d1a6515d60af8575096a01222bac3cd06a2181c52b855517dd159647a8561212e16cc569454d8d7e00920afc5190006138c0af85a08a97000c5524523800628da0afc7b502bd08fe1d883e70bd2148c11f415f8d3a000c28b84fb02be14841a88bf9036f0abc312808d036e0ffa290c00315fd057e001805d09f60ec4014876d06a2057c2aa8bf882bf40fc370409386a20774308405d80ba024c9388b07012601740af8c5524e215220afc09324e201742908549025e057a2a4c50316d51486049805d0a421524049927100ba27f41d585108a9349c45a84521812649c402e88ea8927140c4fc40938006017404981a109362382049c05d0126124c1ec904b0a31124e271805d0126124c35f81b90dda1464634852109f60a8c7bf452180061522249c003203e14a48158b728127000c02e84930a06024a28cc00316e5024e00180928937000c03c4093812601e413bc00318d2240a049c003169e000c1d588e90a2227ea02ec50300ba1484049815f025e2ce202ec50304ee01740498521096a057c087812f0a320a8c36042778126148417b850302be04bc5db41e9870636c20afc55d0ade1e8413b83ee80bb024c290855d05ee12d42b782d5078607a484b84a307de00540af810f093601742a58503120a0a8c28cc3b10d3a14645c5454b89c61afc31b86f7093e39bc2738fd28a43000c2908b408a87000c5c945218126138c2a583e30dda145c15185210d7e06e47bf4521a512148484b86a924f1148600182a307c61bb416a8f7c88fb02fc48440938a9a150c04987e107620d442b2909713a602541f385210f021ebc3938a2908fa28622b2c7e1115a0d442f08a2e8a8715a404987e107620d442a6888714ae2ce484b85428a9b024c2a6909707c64c0c04987e1012a155447f40938aca152c04992030316201a2b2c5650c95152e27d80030925142600180b501662cb2249c4e30f6a16820dcc0031959024e04981b918aa0aee2818b388373024c58b81b9155232bc52941b9a12e140c5884093812606e4049854b141e0aec4eb8493140d0aee84b85031411024e2a582bb18aa024c2818c108127140c62a809317dd0aee2a580b30aca0aec2844565a12e15862818bb68a9723942a58c550a9b140c482454b876223cc28188f1212e49e415d88c9010e08ac3af86de8a93140c481454381ae0f8c39f879f1c0914960018b408a2f000c48445118ad2221a284cbc101ae03642968e2889ff000c60344fb80062efa239c0031759024e0498bfe80c301740308e00880f0e0c0a341b998aa01262818a2e800706e4988800300921dba075c3bf06c611cc20382c922ce059407544bf897e22ca076c22f01d913168218fe9100503f607e89b6897f1d2c4f544b3870a4c7224fc6b316f1126e15f81c2892b25b44be81dd12c1122e2698972890b031c0298e00879f2c641e78b7888b71f543c1404988b6000c28b8049090a0eec5e38bcd20ae209a242c5170006))) (q (q (ReplayFast.packedGroup 6 0x17ec3598fcb083a3ea2167c467059e2ce4233870f0a162cf2167c46716410b3624b853e847b218408b4239879a431a0aec15d0246499a0eaceb320d63aba0b8c455195e15d20b6c1dd0a31042e38586210c4a2fea069c3910336065c02880d2806f0bdc0858517006e0f642b8814702da166402c84fc82170ef41ec80370ae20374624927b220d033e399811903410166018802f05d900de2978059001200a41de80cf00b200dc1ec81470a52217483e403780b2002401483d9077a06540b8810b251a14a429b907d1c3a00dc166807d07420c641fa410b80b2002401481710471016602c810b059e38040ea80c7082a08f2167c10b012e027415f823d251a14a4321423d818e08e611e800105ee0ae2085c3d9077a06a40d78529251a051c06182e9025605fa02cc3d9077a042c0d481af0a52407c946814700620162085c469069a0f6404e82f30142025c166810b059e08e42ce85950d7610d2297c2f70b41042e1ec83bd032a1a14946814702160ba41d0852f1c391a161ec83bd0a5214dc3428e1c857b0f2436980bd0341092612482bc8f970d6c2a547658f961a7a1a8c4fb0d1a0d4428c468d8936145a19bc2c9005204b41e08c690012459c34681690eca0cda3e5c35d09f51f262d985eb0562147a3e1c34b0e491f060dc85430a461b7c0aa852503f2062473347bda216448a3c7c46d03f21c9232bc6570ca619743328fe6890f1304933878f070a0982137c26f0ca6121a314c1890c511eee1d592328f170194105451d88921e2c3de851c8173139c7654003800602e230ec0030c391ee600187b88ccf000c33347b380064422000c003000107ae00181ea8b43000c2d040bf800602fa3d8c0031105030600180c08f5f000c5b847ad80062da23b6c0030ed91eae00192d48f4f000c95f47a580062fda3cfc00318fd1e1e00191cc8ee7000c874476f800624723afc00315611d3e00189ee8e97000c49147418006223a39fc00317c91cf600188fc8a3b000c28e47398006302a399c00316191cbe0018b468e4f000c5bf472580062dda391c00317d91c7e0018a2a8e3b000c5c4471980062ed2389c00316691c360018c0e8e0f000c57b4701800628c237ac00313691b8e0018bb88dbf000c60a46db8006257236cc003143d1b4e00189fa8d97000c50646c3800624ba360c003174d1aae0018ac08d53000c49446a580062d3a34fc00312991a0e001894a8cd7000c563464d80062782325c00315d919260018ae48c7f000c567463d80062bf2311c00315e5184600189148c1f000c54e4603800629aa2f7c00314b917ae0018a4c8bc3000c4e645d9800629ca2d9c00314f916b600189908b53000c4d045758006260a2b9c003114915960018a988a93000c4b3452780062a3a28fc003154512c600189aa8947000c5c244a180062a52249c0031649123e0018978890f000c59f447d80062cb2236c0031629115600189b8880b000c51343c980062d921d9c00318310e4e0018bf88657000c56c42e7872649e2071c00d002e038c19542bb8dd6480c374407b80f603c495142b3845e4ae482340a7814e212a14bc55d205602920f3c6d90db6079a136c3ab053a0d641d942538706466a127c55d19bd069604184fa817702ec0dd415796422f1c2938bcc8127156404883ff0c4a113c405880d0f521c2423692150349020e00181570126093c5b689b506a2410c401880f0eea1e243fd808314622cec4388853171a06e43dd424f8126055c12789b708ce12d45b78a8b06a2063c25883a708aa0a5c11580830f023fa42f08b86849f024c0ab824f16de26dc1a88c3517e9024e049815704a6146422b800306a22d042ed8bf884a7000c28c826d1375024e049815708fa0aec1738467096a4c8415987850fe60ac42b781cd0902128c1e4862304a6123c5e643c98a162f1a15dc467096a4c8420283c90576156404a42bb88ce0a5c15d44058ade0734254840484a70ac41d38557090e0244311844f08d61eb43c4851f0ae5024e0ab825306a20e9c34e84932086202440787710f12024c3fd89d08927055c129895f079a269431285ef0e19094e0c1898713fa0f342b48a6d06b6124a0abc00302ae3054250825302ae159423384b5096215242ac8095054a2cf22a4c977054a15222b2c351136e410c40787890ff628d22a4c0950aaa267a1d2c0031375094e2508157000630544db8c1706a2410c40787890ff620243b884a9146a12d42b78b91039a094c60641578942128c821880f0f12055c136800315fe0dfc5a08417154909b600183512086203c3c487fb146d055e25190430a06203c3c48803031e152425a8467074a055c13643a588ce15bc25a84a9039a09b63ba8351074a2ce45c5932121a21acc136454986a2128c821880f0f121fec2858a188947142c4ce44a196de000c23e8b728927295c22d447d88fa19444c3849302ae1522249c4930902128c25089f913ee27d44f9853f8c3e113c37a44a18a061282251c4c30942142c4f944a18ab20eac0c183cd0ad2116c3e0835b08c6299a249c651205d11f65b7800308fa2dca22dc3cd0ab20ea43fd87e308b61e0223ec98708fa15bc5ba85490952073223ec47d24462dd223ec6eb0ab212a44fe85490ab607342998a6d01fe0d6c3c187fa88ab2ccc2d48b0a880b305c2858be08793140c4d942e78a06) (ReplayFast.packedGroup 6 0x25c04e80f316be08dc20685450212050c26885c4849b146c4ce40c784b2401c4c3900702ee48348ca825912e6134c34e8f2d0c6e495434e848b136e25ac4ce80c7054e18047908f1d0443141c891417782ee09641d24177a4c2075419e900702ee11545ba87ed10721a741d887af0c7a1e943198bfb21963cac2aa880b0c6e1b943ad932d06fa1cea0bbc1d506ca401c0bb814901220e943f68839103e00043d68637044214642a581dd1d01088628a862282ef07541b2824d04420e94000817706f2024419a437986ca00040298335903e0ae20bbc0b103aa0cd4190817702de0a34179867701f10cd60ea836501220164037424d869a0e92110c22103a902460ea8365200e1d8c064809083fb14642a5852107261a740ee86251cca07f47314221867a401c1d287ed0a4614642a5852107261a744f383b103ba18942aa8c6f0dca200c1bc923e83ab401c1ed91e900e6400c0ea8973074a1b9c4de8987195e25aa0eac1d5050e08848798387240e02c41ed8385066a052442a83a300e6400c12685230d3a410c4018809201a1dc41bd8379009d0dee4f381be809f152c0278520849b1b9c6048aa7160228e40ee83550ad61a748218803101240343b8924b037d0756801828703aa2a5c6578af083ab401c110900321e60e8c1ed8385066a0e1c42a9207050e052405884710ad60754310902d09ae200c405900d0eb606fc1bd824d152507563288a510bfa1a741aa81d488e3274465789e2850f401c8018ac5200e01cc14386e716ea1884816880b0fe629b45b382ad094a2d62143d0070a310886039900721e60eec8ca833b050e1b9c238851f20a2088228fd0f307760a1c373810a88e32a9c52883db23d20cce4b58a9309ae2a5a143c3db21e60eec8f4853f050e17ac2a485270a3e135c25042218a5e088478482231e490886110821d1ed90a1e80383db21e60e141998287077614fc19d83350c1a46543d2852f095611c229fd0f30776401c1ed919523d219cc0e4452f9e9a3e4c10f8f1288e311c4002821d1ea511c60b4835f0001072628e81c91cfa11c473a452d87b6489228ec5eb0a92132c293450d8bd618442a4860321ce147a19dc66f0c6502461ed833a811b023439e80910ae5023604680890b51111e28a8bd48883111c2208fdd08723eca220c441087a3eb2223cfc31f52111c7e54505a2ee15f21a3c347069e1cba08cc6a50e32046439244ef89f60f2c29240cf8e96033c38942719e763e741388f5089db131c28e44e5874a089c1c9423f8dda08fa26bc5590122117a24fc1f714850936156824c8333066454b80bd14bd10d621a8bc0892f14ac8d5448d89ca139c73644898d7e00944168aa088bf187c317846288a70eac8cc44358a5a2c6220ac4fd0b09104e0418a7e8817020c37b43e18de24472082c15b02090dfe1188099010a114c31642b381ee03d482382b306fd0e86032806701ee03d434882fc86ff0a3434a8640863349c400041a1879a413a03fc7c9056e0ab431f4061863201fc32880611086214c0d0817f0671068642980cb07b21ba493186d107f5018632886e90ca2036430e831906fe0ba49508f7b00c23f441d08fed23f205640d043a1887a19847dc859f1fe901863288061215642b41878fed0cc23fd218cc3a10c3a0c621d0c65105d20f7c06583e120ba417c1d0822f08261944377865109560bdc7f1861f07250e8632886ef07420ba21f0c6510dde0ba443183a086ff0ba4328837f0c72187443183e10dde0e8632883a087c30f7c2b1437f8ca20dfc1ec856286ff0dfc18cc65101b20c621bfc6510dde3bc4429840b09de1944377807f05d2014c828806f006a12ac17b871686331bbc77840c19f9e19847e4407f8632194403f837f0dd203020d0c75f0bde0f840d0415985420a6c2f540c1a5d601cc5e880c102b10e863d2863309560bdc7f1437f85d201fc32882f709561bbc1bf80c11fbd0dfe174807f0ca20bdc25586ef20a22bbc7f28fe30c3a0dfc3d242f7891a125c39f4159837218347f9407f8ca20ba40ac807f054a119c17b83190742142c4f243a188ce03643068f6e82b30c6425a815900fe119c328852d01b20bdc35f83910c1a3faa1c8c49f17790ba6174810286334a1c24480c309820bf211ec2a50479074e205852917b104ae0e9856f0aba105409584fd0bb90bde2fd82e98ca2119c4e280d91de219440ac86ea859f27147b542938d662df20acc46700fe0564149865101b2183477082cd8bf6414a149c6510526146c22f415998be030c2db815905f908f632880d90c1a2714839419789da135c2a240c7935e109c4ce407f80fe08f400382cd0ab6317c06180c70ade065c0ba84bb0a8a10340d8859d0b2a1af42dd42cd80fe317c058803708ce2cc459e8b210ace1234213897b164e118c227909c847b0b3423380010a2a2ce203fc2cd000201fc2338b3d0a1a2c8203fc2cf059a08f4000846702ea2c3c23382e916722c9c2ad84bb00fe25ec3a8855701fe1e0a174d11f167108f61668467124a0e44167846705ee0c640ba932105d24c8411e897487230bdc18c817508ce05cc5878119160d0c662338b3c85ef0b34282800085d30d1c08b897a859f119c58c42cd859e119c59882e903c625ec59382cd16410ba623382cf03a62c845988b27167a130c25a8411084e10c459e8b0f0d7e)) (q (ReplayFast.packedGroup 6 0x6dc04380f700f6034c130815f07662bbc3e780c881a7170494b81f5041e191c1d9826f0cae0bdc167409f817a027c37440c98a9212841358526813f02f41f8809f045e4c94064409f82ba027c06980f7041d034e0ae8099013e026c99280bd074a019407b82fd0316099c0c4807b1c02034c33c84870d7e1f042a540d3810e034c30c82ea81a7121c34090e301a5083e12e920f08c105761dd815d253209920aec231072a057408ac2fd098204520aed3250b41026e178847f01da00a492f80090136127437d40bd857202f412d8516817b0ae428b83bb241614941dd83f90a860eec1fd807306ce0cf490592a107f20e3c1c683a50a4614643d984ff058a1a3c05e87370e1a1b7c0ae820f1c460e3c31a82ef243a094a177c05103f50ae606e82ef01ba4a841dd83f905710bbe2f880ec82c7145c24d81630d3a14620b1c2ef0a2e1bb4181849b05721bb42d0805d1dea15c40b192c522510c0e1a8851709360db2177c2b905821a7c28d8102858331242d042b9874a148c28b849b0a320ebc3d384ff1aea0e4a159c2b71d390a2e1dc8360827704ec05a84a10792077432542898306381c7048e0d031613b46ff410b82164702143c69d16e909ae2ac845e849b1f14258421b87ae086a0f5c1eb0d8108de2d686c1099618fa119c5210c4a0e4a10fc68d02e631a4106c2b9000107f6114837d0456149418883df093d07c62aa879f2466189429040b78a121d3c05b840483ab1e0c39484e4838b094c14441ad89361462046c0ab1bc224e40468648830b09ac14e820720f505f639584de82e3052c2a1414f93ce179208cc1190d8504f61db849b13d247ac352413386c60cda085c06507ae0e541c3823507ea0bf4260862881df03bc21940e7845e016c1eb800702164974064c0c9238102b60738007015a042e801822f00b60f5c1b788050f32334c0fd40e7815a0eec08586e700b60acc056925d000e073429c820d0193019c078874c815b032424b855b223e016c233813302160f5c056838707ea08d4373877b02fa0dbc01e8129104a007c07380550c1a034e0f680d2826703241eb80ad070e0fd411a83950247125c08ac0650c51034e7468a8c819302b411a8237073a0e6c2ad810b0aee10342a284bd05fa156c056839b021615dc1ce8237046a10342a284bb054e016c35f83d70dce18cc1c383f508ce05f41b78e8f01ee26b40ef8afa815b0f5c02d8309022a156c08586e707ae016c056925d092e136c26c85070b921a9c82f8efc815b447c08a83d708ce016c0be80ad0252489c1c28490815b045490180ad02161b9c02d83d70f46032417781f08193447c02d846702fa00041eb810b0dce18cc35f80dd07c6032407c8303104a00d430680d30882216c31989ac8193016c1eb80c901e2376208ac3d719a60f5c02d811522bd034e0a780d31cbd04560918133104a3762064c3d701924c6c1448c69077a47a40d6876282170f5c1fd838700b60c242c040f381ea0a22069ce591caa39441608e5c815f163c99c4091a30e3c1a02dc04f015e201c801810b00b60244803919501a6045434e80f2822b141c89b40f3954e0d5478a81dd1601034e2269195100e447c31b869d154e0d5478a8f51043e40dc7cb40af809e02441eb832301e60eec270906d0b0e204482e80d3015d03ce1b2804f021603cc02d811512e6410c406870916a61b9c3a1891e822b016c34e8365021603cc000813d17f604544de413d809e042c22685ca821703cc02d80910d5e0ec434e810b06ca000409e863b0ff240448218d05134904f6902896a8217016c34e865101221abc801810b21962024382863b200603cc1998a50822b045441e40f380b60f5c02780910d5e100c8f487ed067a03cc34e810b2196202438282cd0dad03ce02787b50002100c226850f09aa15b460b405ba00e04f45ba80f30fda18cc02d8a6d103a2b12079c0f3103504f6079804f200e100c4c340f3a00e03cc803813d045e2b1209ec04f07ae401c09e84e1158904f6048828706460f5c14480d3051617b418d9007158a19141dd823281e7132c5b0404fa00e14641c98f9f027a2034384804f264a00043a183a4809f013c2904021827a03cc04883d700424a6c0c2404f827a20243b883b10d3a152c1d2804f03ba05c20c2c853065e290a0b8c37d07c904f6048900707ae0ef43da91e90fda249c00083250a96148428c839303fa0ffc34e88090ee2061409e40f387ae0714957854b200e1ba49758171200e1ba497580f302ef481428c41718a1a05c44b941098a320d542a540c7818e0d5c1aa8610818f180c1af86a88123024480381d506ca0004902851b16b1017e7b686551edd00860658e01018e017c1908387046a0c9c010920a81e71aa43418caf0edd031e1ed80cb1c020c8452140ad8336034c056409183aa0d9404880c7121614544d940c783aa0d94048890b02ee03cc88f80910a1e26da048c0f302ee031c37390070fda0aec319810916ea1a74048810b04990246233881f223e31d4048410982121a740bb80c70dce1fb4079810b0dce1fb431982bb08ce401c26a856d18ea024440f824d8c6e3ba2084c17723ee021c06386e70fda401c02d810910161ea45b085550c122d9a084c7ed200e2d841ff8ac481e707541b281770002031c00386e70c1a15dc2bc83f3200e09340ca91f70576) (ReplayFast.packedGroup 6 0x26fa059c0b3016a29620cdc56d0a09064e85793051e2e1334351877b084105fe247829d0b59017e32b865300be194c32c865f1eed05ee02991df100205ea00bc1ed00510046008801700dd058e0fd882501f1057e7ca8f8f0cba3d2a0abc1fb042d054e0ed8e968283054c0a08f4882a7199432d8f90828319647a7411d8066015c23b811d077e01b403780f9236a12a41bf801e823b10cc2c591f28213109c0144103a40a06b2074c69b0e29032e2c880cb1be209146fd40cb8486091c78f402188ce214c42180cb00420e2c23380cb00420f7c1fa83870435032e4218467019603a494485a081d3210c429810308ce01841d98001069a04740748109028214741ac8e95055214820a0c46709f50476233811d08ae000403b8853069a0eb408485191c760e9208ec45708ce1a7c23384fb08ce0d1c1d58183023a074c290839302820aa40f841418196119c3cf88530292210c06e81b30a321b7c2a18393058a07c431283ff10061dd418a81fd06221ad43bc81f703260c9c3e98c83067631ca08ec3a50d3e156427d879f147a1462081c17f02050426084845706e10426233834d10e2013a081c85300a6115c03740c9882200a204ad07d0149023e24d81088073146c014c039173e040c047815f0052495488f86e702ae12ba047c153012a023c4ce874316b2047449b80c9011e267404a8c2317a9032606481030ab60254047899d0502043c014828b09764bea064c095011e2674064810f050103260648b7d02060474047899d202e1a5c81089370282200a04ac731101e040c047899d012a1b9c5f08463178d02560af80950205057e223815282af0ba42264153823a24da0a0d00d1432499480a411d823a17c40148103023a495431b83131de9047608e86e70205047608e8c49005104765e3808f133a132c50c8add17c2469447d80e702ad025692a8028811f023c08180950dce15745ab8028812b2f84081808f012a2f1c2aa811d0dba4aac34b869b00522d6426e8bd4823b15548fb808710161ea43048bcc812b187c5e3408f973e00e60478039047a2c82047c08f0072040c1f18141133a0a5c000835d02a600a45908bc7054600e459083cb0aaa047404a8b58823b040c2aa811d094e17a20a9c08f11f5050604788fb00722f1c11387290f06185443e8a54823b00e40a0408f811e00e45f0811d02832c845ea83cb0df1047608184a90206447c014408f80722c8414e8a8c80732f1c01c808f09962672047c08f02062f1c2aa860702a62d62047c103005228641ef9285126e04744ce808f02ea2f542e78b7c823b040c0148a1907be4a1449b803908ce23ec1578c1b19f500e656e811d028228640af8b590336267401481030072166c39a816283370f3408180dd07c60a5c49b81b710bd057e0818141143208bc003811d01ba0f8c1df815f133a065414b879d126e2df41d592650bc9057e0a08a190052001c0af91b501d62df41e68029020621e41a4878314ae066a0dbc781201a058a0afc11d02be24da0b1c7c5179904760a088fb15ba28640819221133a001c1e6904f16b20efc08e833d06920bd45be40bb8ad60f3405d8d2e8283040c23388fb0282058a0cdc59b17a9058e1ef8029250a24dc4ce815f978e089c3948783105e2a320a0c10302822b720aec0d5234d05560aa8ff10d923fe20aac6cf0d8a3fca014cbdb02aa00a4081815d133a032425a83651432057c5f0816311f64c9402d8add164209f45e6416386ca057c5f08ceb264a2b720afc807020500a60148b9e82bb03240148b9f0f6a05545ed4029951a03241ad8bdb0052286408184b502ab143c49b402987560f340a6856914ae24dc3f18bd502aa2df4014899d209e116a014c2e70051054e0a983cd18d2295c5ea415386ba0c620a8c5c70c5622c2079c5190e1a046c1d2407780ee0d641a986a480ef16cc1a78602804715642b483cd03220eac11c847507d6114c38189c30f021e0c30d900d03461ca40dd8a4902a6054403b8023001607bc33486b10a2202d411684510eb21da434582db0ead01e6910927100f1034e2109333083d03262a6829317b502f6227923b18dd027e1da82a90aa5013e02d86ed000e00044108ea719ee0a1428e82370552146c195402b8056013c376402b8192027c10083db00561bf4069812105920d8c07a90a5128100ae079819b009e0a9c04f80c9017a19d41b1820302ba00ac8f780af0d8d05761248363039103ce02782a7013e032405e83630402048417e815b031902f624080bd01ee019c93c841f0f5a18dc7dd8fd508761ec2069c481009e032405e809f04020f6c37e80f5051e0e1c200801f023e03dc0d440c9809e001c21784190349027e1ed809f045e03ca04fc3db01e6013c2408387013e0d8c05e80f7031606a205ec08308e61b0431f86a503d613aa04fc23516860bf204dc555092501ee04d807b264a058a03dd32500f60d9c92e904b00ca081c04f825303f646d435f81b90a861494302854a813f019403d904b071a0d9c1dd809f0132097417d409f817a027c33e866f0c3201ec825838f07764c9492e8065040e0f1c1c6924706ce026c12f80f9019202c418682ff0d2e1b74401900d0a46279c68e81be819304d417c85430a961494386834b0d3609c204fc6e9017901ee04f904d071e0eec8799325013602f40328067040e)))) (q (q (q (ReplayFast.packedGroup 6 0x782059c0b50c1a02e4062818b016607ce24b81d8816702d425780b9006a012c2cf80b3021a03140c5806501ee010c21090af04c626b40da858b0b9214ec25e82fd0372021410592931d1a07c452040b9817202d430640b9816611dc0ed40b3818a062c0698189018a07bc0e580b50c1a15b40c581db00ae321c4b4917d225610cc93e858b0cc602cc03380f507421bfc3fe830f03e602e2108ce8d147502ce05a860d03b644ac02b917d09c606cc19e904525e60a2407780b283b7076c76582031d79079612181fd1d7507866ee8de909da378a080c1d31da903f676382431dcd02ce3fe8e8d016622e205cce8d135a28ea05ac0fd036603140c580b50172040482280f501e2019c9118497050619e40da80df10622e92080c0b9016a062408080b9016a11dc07e80c500122eac91184a9174a19cc11c87b6820311dc70c81de817302d423b8189020202e40ef81db006a05fe0578420820302d407e80c5001229ec5d584a9035a2e9411c8ed4816b040407e81b3021a03140c4818b067a138c0e581ef0952029c5ab90450cfe034c14480b514f22e8447781ad011637a205ac0b511e9034e01a80d2820303f40d9810d018a06244b0898d035a04040e581ef09522d5c822889f0cfe17da080c235131d03f60d9810d018a06240c580fd208a03d40338497039605fc23b8083104a0d8c24486bf10ca077c14e81011809076e10d82431d7103f60ed847703c204340c480fd0d7e02bc1b18e4703e2002437980b881fb03141e6810d03120cf40ef8025001201942548083092e0d8c824848901fa2fd42d58c3d15f5076e0f0810d018a06242b681cb0952029c0f78b570cee19fc33e81db09f2009402b92f30dfe1cb413188b683b70cf48bc89690ffa0a3490081db113907860d9810d018a06240c5833d01ba079482281e103f72d5c0f7c52b0de225a42d341e18396138c1e6867f02c6010c14480b503c223dc5f441e581ba026a0f0ca57134d076e1d487fb0f0640ec48241d9806a06d420f41d783ae085c1018faa83af3e9c0e98fc0836b156c0da41d19e3a080c78c415f88ee057a072c0e5042e032a0e5c56d092e072c1f041b9904a0cc20bfd0491bb60daa0b1c56d03b648020abc1ad059a273a091cf5904063d7a08ac21b1ead04360628297031615741f783850f4203dc04b812281e7062c0c480c501ab03cc2c291a70316062406280f30ade051c1ef80d50b0903ce2b78147071a161403380f509fa125c08640b981723972062c54b01120d8c1b28047014a031428b8175095a03cc2d686cb0d8211cc045823d016a379c96f8e0a81e721f43c08783201a1ca412482270db21f1439f40c5808e026e11a8008808f152c044836506c6062c04d80470dda03140d680f31dce088458440f38c6e1eb40798e4e818b01940c582f1018a012411b82570552188a062c2f322a5026e044836506c6062c04d8235028a1b8c17e81f1012e454a04dc237046a1ce2044c5a10112145c04d836700f64654032854b0312062c1bb811502ae0314283816321560b5a0b1c5072222075a0abc6370f5a0794094ca91147d04568ca822116121eb420e81150c6e1eb40e98203025216c48568fd48253458c7e041159e363d6c1088f40818b12ec26d85290eb9026e1b580890a2e026c03280670312062c1df80c502ae04a48da92f708ee1d240b140c58312022428b8065022a031409491b50b9a11dc0b1c6ed0d7e06e47eb82031f7904561bb85a0818b152c0d680890a2e019c032809b077e0bf406282df03f6099427d879f05e2152c08a80f90162030c30c833d0b061b6c258817f0ad6270208ac4ab0cf619f477340c585be07ec132882502c62b841bf409b8112145c04d80210a960cf427d879f018a19341d382a907ce1e0c80883ff0db1031604485170a96026c1b584fb018a0194033818903160cf40778235046e04548da837709f20b4414685ed071a0e0c8aa82e105b9045616a818303c2116c39c8b290de903160c4802100ca019c19e80b101e20314412925f03b2045409481d10e02140c38f41d183c22704154866b12e60744383409b8a960cf4133809b0e4a18fc236878f052a06b411287530ec20e6413f80b10c721bb4390409b8a960cf43cf81c90136091c0f7409b8ebe026c3dd86250925091e0e481f90f3e0eac1f387850eaa06b411241ef8cd61ccc2ed87268113091c2a5807b01120aac29040a980f61aac82180a905a502261b3807b232a39cc1b380dd011231540eec63702771eb4751408986ce01ec28b854b049a07742ba808903de04ec90941ef80f606246248e0117a206e40f7424d80f61482124c24d0db5091e24d836a83df07bc6fc424592d213da014c5ff0051090e2248028847b12640144239890600a211bc513005108d62858028845b1404014421b888600a210bc43f0051083e21e8028840710ec0144201887200a20fec44b005106b6300802882bf12340d641418282057a048cf270121038e1e180e2812b338c04a413385ca04ca035c3c100d507de0c186ac8257047c09541f187c6020a0b5d28902d507be078884e83db037405241eba6420f3a07fc55901fd079e0f385a483b7156c2c684bb202e17cc26c90ab001a48a20e9c44500510726333875f053a17aa0dbc2b705620a9451d41ad9cd613a47e540bd896e02f2059c0b30f36) (ReplayFast.packedGroup 6 0x9a403c869e802700841ee8469012e004c000409782ea20ea004c00902ea0832004c3dd250a025c0268008812f0b2c92381288013058404b906506ca477425990870c6e1eb42fa809d0a2e00240a98f6309ce39a204ec0210f15025e0d2812880f30b2c0d240778e1a045c34f406b8d361592028cdf31e920384712404d806e013402880790ade15740f4812b0f420fbc04e8097057e101a028c04d006e01ac0d0805102a2145a035c0a30d1a03b2028c04d006e068428b8021019e164c3bf81e3199a01440358e9f00ee192432586230d561d7c38384b7082e159c3c48ac280ef189408686f90e4501ae148813a80a3180c29384a10aca17ac30785670a9e1a8405e404d80020134028868d0146033c0a8806b1d2a0d642a5406b809a014434683c10146033c08c85d30a52054401080771d0a01ac0b587b280d7030c185806a80ef21043c9820680a301341278125026e01440b984fd02f61052026c04d00ee03740284077809a037403b81470616493c02981c30ae216820a3c04d01ba01dc1859283249d01360268001006e0dcc0a38e9482a300840c2404d80ee05440508021009a06160e480ce809b02742ae840900990546028851680ef06140288037000201dc0c2851702a217520c2c001006e00840c280a300ee033c0e485d4830b15bc2ae91f50f4217741c180c300620c12026c30b01ee071c2c2804d07dd051e01b81f680a30144029801b249e1e82028c56f0b0a051c0288383220d05c637681072599046601081c908d204643bf892702db39cc290816d0a95046601b8001043e249c1b485210a963c0c28c40cf806e0084067877f043d033e2d9863f08da0a540e791951ce5028e01b92ed0bbe2f64051810f0a52151c00085d100ee3bb408c80cf0c0617641cf8564823300c41fe40cf8ba2008405185df25da00dc1c0807703d60da408c80cf053a06142f4872f0d421c720b7c21b04063a741418e96827f21248bf8122823b10cc2c580f7023a47ba03fc07f0765048e091813f04363e92016c02d083500562c58589002a42aa049ca7714f225840498a40810b0d8c164808506620e3c1c38941030e430a08fc11f0f41057e93a83012216182a09fc1231f6104ce021821503b104060af8c1680c73b1c76f82011da50106031855b0086018c07e810100c6156c09982c90a6214a429581ef22c605bc2798041027e0cb435c86b70b7a49d40f3925a8203018c0b481ee81fb03f42bc81e50201018e346806302d20d8c3b3806302d214a429584f480c704cc027817100c6068c376819e8347175c21b82e2833f05c403191631dce3a9c74982190a9505c680386ed02e10106294852b008105c6294852b02e243fc294917682e30fdc3b29028826715742af8133063d011638c80c90d81010687f84f2804f0724236863f052a16ca011c3a925fe1f5c3c18023099e1c1a005c045033e0fa43c18781031e01043f281a30b5e1a64013866900161f7c16384b90ef21da4309824108b2189a091c24304063f1a030c06102e2148a08ac123048604520e2c383229d06b60a980dd011b01ec04641a1893607b20a1c2ed265a050a0bec6a50d3a05f20a8c1512359067685883832119062e570822f0389058e0b18e33042e38c20b1c1fd043638ba012c0250d9a22fa0a9c13d049a0aac2a5413d81ba1a340f6815102a6037434681ed027905763fe852482a70ad42f08603034215220a8c16302a603740a8815d18bd05fe10d82031f6505460bf815102c505fe0a980dd02ba4a1a0b1c15302c61494151807b09f5058e0a98521053214920afc6b31729055e01a81da82a703741ef92850135054625a80dd00121afc0128391056a20b209ec5ad027a1b02094c68d00b9046e254860c8203040475e410d879a0f2c36c8021092503ce39a900d099e1e0442240b98ee602e42d940d58a42132c1c940b98ee61f0a059c253211901d60538367031603140c480b900ea02cc11b8b6a8167031405380b30c1a02e406a80f300520d9c0c5818900ea18dc34e8ee280eb156c80b84bb00ea1632079c0d50312031405380b906ce062c9018365067a03cc166896b14da29d42ac90432432202408d8705153616fc36b40f38d2e405c0b340d581662a9c0c480c5014e0d9c05980b901aa15b412281ad014e0d940c480c506ce02cc05c80d52102183424b84bb089a18dc14392f302523dc206ac56d0c1a480431b8287154e06b477140d39eca085c7af40b9814e02cc5e880b9059a06b411a8a9e8173029c04d80b30c1a06240af860d182e2a8474e82a1055a2cf40738afa816b0e3c94c82528167029c06281890dce07ec911809a814f03140c580a701a6029c01a80b300da015c0c4800902fe077a059c0a701aa03140c584a903e5029e07980d5016603140c4818b016a029c25481cb08ee076c3de8150814f062c06280d5014e02d62ad8ef90a66125c25d857d08ee19fc0ed40a781e60354059810d018a06240c5818302a60d8c0b1815709c62d5c05c911d014e19fc33e91b70169058e0c580b301e6054c1b180c5031207bc0abc00908ee1afc0ef41538c6e05460ce8a2e81ab03140c4818b01aa183405980c50312062c0ab8e4102a2058c11a8a3313960acc505415182ae05445048a2d056627220a8c4c9098e3b8c65c8ebc8173035c4548e0502a612fa05ac1510156)) (q (ReplayFast.packedGroup 6 0xd641f487810f06403413b80b100ba08ec21683a5009e02ec02c405d80921a7c1d5854b06b20fa43c190110081016603783b280a30024291846f201a1e04136854a809f0e9401b85170efa1ca43c1804907561f2c1f44021817200dc28b8021008e40a2026c0090a45008600484fb0a46150c010869e8083013c29040218756053a004c00b0042002401b85170f221682013c4771d55008601b85170012008402683a50ab2009c02880590002010429280a3053a05f43924059804e013401b851700f60694387805c80a3009c02680370a2e014403d81a50e1e0772028c02702e2010600483d906de4132013c0370a2e00840208027232a05b2020c009058200dc28b9195001200842428207018e0dbc4b1854a806f0144020815301ba00dc0464041806e1a7c08183a4806f01042928051006e010405b80dd01ae381414f854a808301441de803701ba43cc24d804121be4b6c02c91e702850166028836501110106028849b0082014412c849b077a43cc0ca8059062e0dba02cc0bf00a2096424d83bd01ba0164034828d0ce6204c2a5405181ba01c409e916e80931db4004879e80833154028402b9cf607f40e98f18803f007c0318049095a000c374401f80c6001c02481690ada15e401580410ece213490085a70062007c29d80cd014a02543cb91e100d718340ed402b8056018c02485790ada001c0b48041003e03d40338767109a169c29d84c1019a007600e82fc80c705a40fd804900c6000c255406380c6495428b81531d4d018e0b481fb25d604a2024c0490b0201040358063109a04d4083902880c70124035807702d201043b3930500c501de0208107047d01ae02492ea80a3054c0ee404982d2012427c806b00ee0104028806500b645848a0405187aa01048f4807b0012145c82280ab02a6023c02840778dda01ae0b481ca809305a43b3804186ca029a00fc04116ae05a48da856d06c61d9c27a853b0a7a010488e884d0262007c2cb806b2652012200fc36305920594075801f1096012c042406b80820d8c0b48767223a19fc02181da8093175c375404591ea4b2c476402b8ada05a422e932a80070124254802b09f6000c254852509520cfc1c9400389520e4c2548481000601e425480030a4212a4022862507fe202c3d484ff0abe1554240844f245a11ac207808722a606bc0938383070e0a3c338813e805700ac254806b00061204291803700f100ae03584a900ee15540228003090206cc0c883d101664cb46348c5513ce021c01580010a42052c1da862507fe200c405900d0f5206fc23582bd089e0b14336847c816701ac2548003090201e61d285550a4202cc27f407780d612a4001848100ee0e9405a805b001201e42ab864d0166101205ac557094619ac059c44f23fd01e603584a9074a000c803852507a6148416c851880ef011407b932c805700ac1b787e880d712a41c9404589520e4c25485550902000c290862507fe202c3d4870d01920112027c3ff0725012625480030a41011691684fe805701bc015805b000612a4376806b0cf610740278077008a0d6c02482a90c92032431140499eaa0d8c0244077883a19ec00184a91eba3edc03b86230d361ef47dd407785521894360406b8056000c254848100ee01ac2f584a10aca01e42938c6f089e1544312922e80ef016c25486ed00de00ac07a80ef0086011c0678ec706b60112037c02b09520c7a027c52700f216d42f5402b80de12a402780f501de03dc254814500ce00ac17e81690e8e06e2037c0770a5a157c07b9279035604e4037407781ee0e1c972405581ea0c72001c0bd00aa01dc001912b095203d407b80c5071202d48578bc5018646dc0598677020e033e0678f9a818703dc1c4800300aa03d405a8bc5017a12a433e80c2819f3e1c1078f8c818703142a58eb71d4e088c77340bd80aa000c07a80f7122202d6958819c8147481430140558006015441987f701ea12a489580b510da24440518e7903fe152a05ac4a900064ca42c5805510661fdc07a912b018a019c21080a30a963aac74c82231d95025e0bb800080ef12a4008c07b001700e40004003895202f407a80f700060044005842904a619c404b400b895203d405e800a8023000c1dd84a901ee03d405e80b507f6002e33b815c800712a407a80bd0006002c06281070dda14947aa87bf1c59002e00180cf017a12a40618518800703d425480030012002c0088077040a0e3c80c81c10ae2477a03bc00b0952000c07b827b01ea02f4210833900de070402b82530ce219ec33e80a31da5002e25480030012031405c9028800703dc07a80bd0952000c062806500ce13ec2a5800b0a860d14814400b818a002c338815c80170efc132825314020b7a001c4a9019e0e9405e8651000201dc26184fb0a960d6429183a909de0fa43c0900d04ee1e0c39482810226000c4f381bb022205342f282d50016292203bc00109de13ec2a5835900ed033e25482f125da0c7a061c3a5000213bc34484fa817b03d407b818a814702f41078e971d82028c70440bd9dc2383474e80a384e611ec23e409d8212244a04bc7210a4901e62b280c90a4d004e93880ec8013004c00480370a2e06b40098009006e0e9428b81030001002601c8001002613ec28b800900f2054c1a881d507d901e663481ec802705d441d80130012) (ReplayFast.packedGroup 6 0x5c03380650862076c21180af00ea1d241ba40178006014402c8075001203c4043802300c614e429b85290a66019c0328027013201f4051803d021e04d400281f1092a06041e28559107e024c39887cf101e092c19483410dc10026001802300ce002400b853304f2028c04281350441005e00180650046018c2188016805308d44f24011802207f410d8fbe80233f2410b8fda8013008c004804300ca018c218806a8013010c032802300c610c40ed800300a20164033804301f2002404080650046018c21886790f7a075c20590272362039406f8ae88013000c07c805100ca008c031843100ba14cc03a806701b6002402c80270cf202ac00887bd03ae102c09091b702be49d48f740278046019403184310a6602ac0ed401d828200a407d8091043a034a004c0230a66019c032800900230854051400980ca008c29980ab0012017400180f901b601d4008817900f10046008800300f1004600180650046018c218807500e2039c31b8633232a075c015805f0022059a004c02300ca017400180f901b6018c2188075001201c4047925d00b61afc08082870c6e010c0bf8fd280130bf400180f90162008c031805d0a6601d403380651782020c0909049014605240ad8bfb00122e3c54f8345004d00261168a2f17fa08e4227809c8007008c29a8529000603dc033804b00120072001c04700aa01d4011804d00e6000c0328063086214a45e0808300ef064c0ed40558006183403a8023009a01cc07b80670096000c03280630862017429c85370a6a14cc05b86950b3e427c08a80b900aa4ca403b91ef252e23e412a83a10f1a041482440778f9e02d403b864f077e104a02ac0030d2a01541ed8397211a18c205cc5c3015e055205bc0750046013403980f700ce012c001806500c610c429a85290a6602dc08a80430842064c055927920ba07c419884351d4102de03a8023009a01cc07b80670096000c0328063086214d42948533016e010c2108193015649e482e81f1066210d4770821b018102de09186611f9a080c7da40b5836e290414d8a52816743cc02d824b038902b610e822303a1002608f80088027004c00440ab82660022054c0fd0011029e0fd8008814b4cac00440a3836a0022050c1d90011027e77c8008812f066c004408f815a0022046c4970011022638d8008810b2a14004407f8b76002203dd255001101e6817800880ef48840044071a06e0022037c807001101a63d0800880c715b400440618ab6002202ec56f00110166373800880a31604004404f8af60022026c577001101262ae8008808f046c004403783a63e02011c07500ce00dc02380231d55011e0048037008e12a407b804900d63a642cf8283215e3b3476580cb04c619841118a4e8093002407b8067095201d40b7821b00d6010c2cf8283215e10842ad8e7d135a098c2e48193043a1c44771404780120734021804180823b241018eba8083085c0e98eb88043008476c4037a2c600240338065006e07342bd804301f900de00484a9009603dc8bf912b08661bfc34a811d0ffa26b41318210804f009c011c21b04063aa413c8eae8043085c7674011a3161dda004c0210022008c01b85170042016c02680410766011c01b8517001201841d2823313ce1e9c0dd8735202220da023c041004209d40114021804213ea011c52500820ecc290829b00820ecc02c82cd0dd23dd2010c3e30012060c02840098d3e002401b851705e2010431987a50042069c020807f004300240008041004204b415d85f080430104004800100f618cc3d28c550c6e1eb47fb4009800201040109327074a00243d58021006e145c03d802300b60f5c023864d0ab219ac35583b701521a741e882c50686200c90c8779201a043c11490950092052493b9148808f008401180370a2e016c02c80410766013c3978603055a17f41a580471e95013e02083b3195e152a011c3a50042008c292807b00b201041d98159009e19ac2f586ab03f217f434e8f331ee2141c104404f8a4a01ec02083b302b201641158ce70c06013c2ec402380420d9402e40218042008c00f806280470d8c00f802280c700dc0d2851680470c1c1d280410766002401b851709f6148c0f887b900450176020926280b30104306404f876e063c2624049806e145c023818c808301240108543009e0e9401b851707261554004852309fe279c02c852508de1cd480890710082146403d87d9063d016601b85170012148c3f687e90082200c8069015008e0002027c0490012148c3d38543004200dc28b80590e6a343436f84ff13ce11bc80a81bd0a4a0004058804e80b3008439490111492410c41b80870a3218641dc80d504ca46dc11880370a2e000c0048876809f0f5c08540498092401c01b80490a2e016c292804f00b20e9428c80090f0e148416c839280b300dc024851700b6149402783bd124e14642a586870a41012602484fa809f012427d9007009e016402e8097074901761dd80370a2e016c02780030012028497686170352038c77680da80b3013c02486c3009200dc3529205074a145c97685150e31013e024932509f5012601b85170006002402c804905e20e942ac85230c0e013c28c80b101e609da024c54b009214841c987cb013d01661f180518d3e13fc02885250012148c3a083ab0092008401b85170a96))) (q (q (ReplayFast.packedGroup 4 0x379410984c710d62594460874501161e54016402180c6008c036401d9f023e2c2768e4a802f018c011806109761dac2f1401180c6008c008876b2321004600b80630046004403a8eaa802f1074031802300221b547654011806a464a004c4f90bce018c12840058976027a001c065004614cc03184310006005c0ed8089025e0282001c00300a201940118063086201d400480110c72005c0158005005201643408a7f201215fc08a80ad004d0016015800300ea002407880650046018c218801702c6004431c8037000a00f400e868120120454013821d0041007631c8a7f003a03ec23c8bae807b0b0c8794037802218e400480f1051a00dc03381f5232a162c84683db0c8100de015800300ea002407880650046018c218801702c6004431c85290a6600dc08a802704e600f4056857f0d02017c97d804102f215845dd404193ca08b459b403d80ca008c03184310006005c02e8009002200ac03a80f102c60084037925d033100de03a8192805701d4011806303e2005c03284310a5201da00bc283002d009e0138217006d009e7c182031f11008611a8a7a802f008c031800300ca10c402040118046018c00180510022409403284310041004600180650046018c218801100ea0024078800300a2019400b80d901661baa00bc02300c6) (ReplayFast.packedGroup 3 0x47c2006c42b00c6168c03084bb0a8a0054210800f001a06c2005c0030015008603180610976119200cc60d00320026004842503b5006601a84230e92107400f8009084a0b843e383748023018c25d809f030e1172004c0090032004400ec063009e007c00e916301510076046806309e645740ed40098022014c02b801f0012076a00cc01100ea060c0108031031a006400e8e4b1c92458c1218e4c803b138c01185f9003a13c427686c91f09008e01184f11d55008e75791630b62025a00cc075004200c40c6801909e2458c0124019806639e40188e3f00c6008c0088017005e00c400f815700323ae42dc80691d12)) (q (ReplayFast.packedGroup 2 0x1712003c07b003e0164003800b114e002c1db84bb00c203fc3c18044800f001c002801f00c60184068800d014a01fc1708541032d0016004801d000a007c33f9163014e025c0c381890bce1af48b180970b7a1a4c0078022800b0044002800b00360292011c0e91de9005601d803f00d1003e17f8301077e) (ReplayFast.packedGroup 1 0x1c8001000a000c04d4005802e0064005809b000a002c0038195009202540098089002a42fc0104007803e001400390d305c200140038cb9083a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26601 : (runProg 6 (evenMask 217) (s26601,get4 s26601 0) p26601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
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
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h60 h62 h63 h64 h68 h80 h84 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s26601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z5253,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5823 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2648 60),(R (R Z7068 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4627 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R (R (R Z5373 u84 84) u100 100) u102 102),Z1172,Z1172⟩,⟨Z2030,Z6164,Z2030,Z2030⟩,⟨(R Z2889 u88 88),(R (R Z7408 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4882 u63 63) u103 103) u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R (R Z5505 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u44 Z2244 44),(R Z6356 u88 88),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩,⟨⟨Z563,Z5121,Z563,Z563⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5679 u63 63) u102 102) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6554,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3614,Z7688,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4047 u63 63) u127 127),Z35,Z35⟩,⟨Z1004,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1004,Z1004⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6044 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 Z2749 62),Z7099,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z287,(R Z4758 u100 100),Z287,Z287⟩,⟨Z1208,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1208,Z1208⟩,⟨Z2049,Z6212,Z2049,Z2049⟩,⟨(R u62 Z2965 62),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z488,(R (R Z4965 u63 63) u127 127),Z488,Z488⟩,⟨Z1394,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,Z7536,Z3417,Z3417⟩⟩,⟨⟨(R Z694 u16 16),(R Z5160 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5717 u102 102) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R Z6600 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,(R Z7731 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4276 u84 84) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5316 u84 84),Z1105,Z1105⟩,⟨Z1824,Z6082,Z1824,Z1824⟩,⟨Z2817,(R (R Z7196 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z323,(R Z4792 u84 84),Z323,Z323⟩,⟨Z1227,Z5438,Z1227,Z1227⟩,⟨(R u109 Z2122 109),Z6284,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7449 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z508,Z5037,Z508,Z508⟩,⟨Z1416,(R (R Z5580 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R Z6452 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,Z7594,Z3489,Z3489⟩⟩,⟨⟨(R Z771 u80 80),(R Z5196 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2552 113),Z6668,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,Z7773,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4467 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R Z5340 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1942,(R Z6124 u88 88),Z1942,Z1942⟩,⟨Z2853,(R (R Z7305 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z357,Z4821,Z357,Z357⟩,⟨Z1323,(R Z5474 u102 102),Z1323,Z1323⟩,⟨(R Z2188 u108 108),(R (R Z6320 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7475 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z544,(R Z5077 u84 84),Z544,Z544⟩,⟨Z1440,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2383 45),Z6500,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3536,(R Z7655 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z901,Z5217,Z901,Z901⟩,⟨(R Z1604 u127 127),(R (R (R Z5785 u63 63) u100 100) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2589 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3811,Z7808,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z984 u84 84),Z5261,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7072 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z261,Z4659,Z261,Z261⟩,⟨(R Z1195 u88 88),(R (R Z5377 u84 84) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2034,(R (R Z6176 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u49 Z2895 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4897 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,(R Z5524 u103 103),Z1368,Z1368⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6366,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3337,(R Z7507 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z599 68),Z5133,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1487 93),Z5688,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R Z6566 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,Z7697,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4155 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1042,Z1042⟩,⟨Z1787,Z6052,Z1787,Z1787⟩,⟨Z2764,(R Z7114 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u102 102),(R Z4768 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1212,Z5420,Z1212,Z1212⟩,⟨Z2076,(R (R Z6236 u16 16) u80 80),Z2076,Z2076⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7434 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z495,Z4986,Z495,Z495⟩,⟨Z1401,(R Z5559 u103 103),Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,Z7554,Z3452,Z3452⟩⟩,⟨⟨(R Z718 u80 80),(R Z5166 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z6612,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3675,Z7739,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4316,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1114,(R Z5320 u84 84),Z1114,Z1114⟩,⟨(R u44 Z1832 44),Z6090,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2836 u103 103),Z7238,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z332,Z4802,Z332,Z332⟩,⟨(R u93 Z1281 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2152 44),(R (R Z6298 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z7453 u16 16) u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z512,(R (R Z5046 u63 63) u127 127),Z512,Z512⟩,⟨(R u60 Z1420 60),(R Z5599 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),(R Z6460 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R Z7635 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z776,(R Z5201 u84 84),Z776,Z776⟩,⟨(R u29 Z1554 29),(R (R Z5762 u100 100) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3756,Z7783,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),(R (R Z4554 u100 100) u102 102),(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨(R Z1147 u88 88),(R Z5345 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1947,Z6134,Z1947,Z1947⟩,⟨(R Z2864 u64 64),(R Z7340 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z4833,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1333,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1333,Z1333⟩,⟨(R u44 Z2199 44),(R (R Z6332 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7480 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z548,(R Z5084 u84 84),Z548,Z548⟩,⟨(R Z1460 u84 84),Z5633,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2395 45),Z6516,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3559,(R Z7663 u88 88),Z3559,Z3559⟩⟩,⟨⟨Z908,(R Z5227 u103 103),Z908,Z908⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3821,Z7834,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R (R Z5267 u63 63) u127 127),Z990,Z990⟩,⟨Z1723,(R (R Z5849 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2682 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R (R Z4707 u63 63) u127 127),Z267,Z267⟩,⟨(R Z1199 u88 88),(R (R Z5386 u84 84) u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2039,(R Z6188 u88 88),Z2039,Z2039⟩,⟨(R u113 Z2933 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z460,(R Z4941 u84 84),Z460,Z460⟩,⟨Z1381,Z5535,Z1381,Z1381⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6382,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3373,Z7516,Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z6578,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,Z7708,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4194,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1076 93),Z5298,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6062,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2783 u102 102),Z7139,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z300,(R Z4775 u102 102),Z300,Z300⟩,⟨Z1216,Z5426,Z1216,Z1216⟩,⟨(R (R Z2080 u102 102) u103 103),Z6254,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u60 Z3002 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z499,(R (R Z5011 u63 63) u127 127),Z499,Z499⟩,⟨Z1407,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6428,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R Z7570 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z722,Z5174,Z722,Z722⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2528 49),Z6622,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3682,Z7754,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4336 u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1120,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1120,Z1120⟩,⟨Z1894,(R Z6100 u64 64),Z1894,Z1894⟩,⟨Z2840,(R (R Z7293 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z347,Z4806,Z347,Z347⟩,⟨(R u93 Z1293 93),Z5460,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2172,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2172,Z2172⟩,⟨(R u60 Z3067 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z525,Z5058,Z525,Z525⟩,⟨(R u60 Z1426 60),(R (R Z5607 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6474 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3506,(R Z7640 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5769 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,(R Z6700 u64 64),Z2575,Z2575⟩,⟨Z3762,(R Z7793 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u84 84) u100 100),(R (R Z4560 u100 100) u103 103),(R (R (R u68 Z192 68) u84 84) u100 100),(R (R (R u68 Z192 68) u84 84) u100 100)⟩,⟨Z1155,(R (R Z5355 u84 84) u103 103),Z1155,Z1155⟩,⟨Z1981,Z6148,Z1981,Z1981⟩,⟨Z2869,(R (R Z7398 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z380 68),Z4852,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1347,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1347,Z1347⟩,⟨Z2235,(R (R Z6341 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z555,Z5096,Z555,Z555⟩,⟨(R (R Z1464 u84 84) u124 124),Z5643,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2421 109),Z6534,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3566,(R Z7675 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5234 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1639,(R Z5802 u102 102),Z1639,Z1639⟩,⟨(R u113 Z2614 113),Z6950,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3827,(R Z7841 u64 64),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R (R (R Z5276 u63 63) u100 100) u127 127),Z996,Z996⟩,⟨Z1736,(R (R Z5865 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2734,Z7084,Z2734,Z2734⟩⟩,⟨⟨Z276,(R (R Z4750 u63 63) u127 127),Z276,Z276⟩,⟨Z1204,(R Z5398 u84 84),Z1204,Z1204⟩,⟨Z2043,Z6200,Z2043,Z2043⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z475,(R (R (R Z4951 u63 63) u84 84) u127 127),Z475,Z475⟩,⟨Z1389,(R (R Z5541 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6392,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3385,Z7525,Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5151 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5710 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,Z7721,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4256 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,(R (R Z5309 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1819,Z6070,Z1819,Z1819⟩,⟨Z2787,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z314,(R Z4785 u84 84),Z314,Z314⟩,⟨Z1220,(R Z5434 u102 102),Z1220,Z1220⟩,⟨Z2107,Z6270,Z2107,Z2107⟩,⟨Z3045,(R (R Z7444 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z503,(R Z5025 u102 102),Z503,Z503⟩,⟨Z1411,(R (R Z5571 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z6436,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,Z7582,Z3464,Z3464⟩⟩,⟨⟨(R Z746 u16 16),Z5183,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),Z5738,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z6654,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3691,(R Z7765 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4356,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,(R (R Z5332 u84 84) u103 103),Z1138,Z1138⟩,⟨Z1934,Z6114,Z1934,Z1934⟩,⟨Z2846,(R (R Z7297 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z351 u103 103),Z4815,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1315,(R Z5468 u100 100),Z1315,Z1315⟩,⟨(R Z2184 u108 108),(R (R Z6312 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7464 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z539,(R Z5065 u103 103),Z539,Z539⟩,⟨Z1430,(R (R (R Z5616 u63 63) u100 100) u127 127),Z1430,Z1430⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6484 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3525,(R Z7646 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5775 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3773,Z7803,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4588 u63 63) u100 100) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1165,(R (R Z5365 u84 84) u103 103),Z1165,Z1165⟩,⟨Z1987,Z6154,Z1987,Z1987⟩,⟨Z2877,(R (R Z7402 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4860 u100 100) u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1353,Z5495,Z1353,Z1353⟩,⟨(R Z2239 u108 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,(R Z7489 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z559,Z5110,Z559,Z559⟩,⟨(R u29 Z1473 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2475,Z6546,Z2475,Z2475⟩,⟨Z3589,(R (R Z7681 u64 64) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z941,Z5240,Z941,Z941⟩,⟨(R Z1655 u80 80),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R Z6980 u88 88),Z2628,Z2628⟩,⟨Z3859,(R Z7852 u64 64),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,(R (R Z5257 u63 63) u127 127),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5824 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2651,(R (R Z7069 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),(R Z4636 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1187,Z1187⟩,⟨Z2031,(R Z6165 u64 64),Z2031,Z2031⟩,⟨(R Z2890 u88 88),(R (R Z7409 u16 16) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u1 Z420 1),Z4884,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,Z5515,Z1358,Z1358⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6360,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3331,(R Z7501 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z565,Z5122,Z565,Z565⟩,⟨(R u93 Z1484 93),(R Z5681 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6556,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3615,Z7689,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4083 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1007,(R Z5285 u103 103),Z1007,Z1007⟩,⟨(R Z1762 u100 100),Z6046,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2750,(R Z7106 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z290,(R Z4760 u103 103),Z290,Z290⟩,⟨Z1209,(R Z5408 u84 84),Z1209,Z1209⟩,⟨Z2050,Z6220,Z2050,Z2050⟩,⟨Z2992,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z489,Z4974,Z489,Z489⟩,⟨Z1395,(R Z5553 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6410,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3418,Z7537,Z3418,Z3418⟩⟩,⟨⟨(R Z695 u16 16),(R Z5161 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R Z5718 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6606,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3665,(R Z7732 u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4280 u84 84) u102 102),Z88,Z88⟩,⟨Z1107,(R (R Z5317 u84 84) u100 100),Z1107,Z1107⟩,⟨(R u44 Z1826 44),Z6084,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2820,(R (R Z7199 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z328,(R (R (R Z4798 u63 63) u84 84) u127 127),Z328,Z328⟩,⟨Z1254,Z5439,Z1254,Z1254⟩,⟨Z2136,Z6286,Z2136,Z2136⟩,⟨(R u60 Z3054 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z509,Z5038,Z509,Z509⟩,⟨(R u60 Z1417 60),(R (R Z5583 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R Z6454 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,Z7608,Z3491,Z3491⟩⟩,⟨⟨(R Z772 u80 80),(R Z5197 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R Z6672 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3738,Z7774,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4520 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R Z5341 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z6128,Z1943,Z1943⟩,⟨Z2856,Z7315,Z2856,Z2856⟩⟩,⟨⟨Z363,Z4822,Z363,Z363⟩,⟨Z1327,(R Z5475 u102 102),Z1327,Z1327⟩,⟨Z2189,(R (R Z6326 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z545,(R (R Z5078 u84 84) u100 100),Z545,Z545⟩,⟨Z1442,(R Z5626 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2384 45),Z6502,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3542,(R Z7657 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z905,(R (R Z5221 u63 63) u127 127),Z905,Z905⟩,⟨Z1606,(R (R Z5790 u102 102) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3813,(R Z7811 u64 64),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),Z5262,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5838,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z7074 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z262,(R (R Z4671 u63 63) u127 127),Z262,Z262⟩,⟨(R Z1196 u88 88),(R (R Z5378 u84 84) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2035,Z6178,Z2035,Z2035⟩,⟨(R u49 Z2913 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4920 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5526,Z1369,Z1369⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6368,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3339,(R Z7508 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z5137 u63 63) u127 127),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1488 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z6568 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,Z7699,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z5293,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,(R Z6054 u88 88),Z1788,Z1788⟩,⟨Z2773,(R (R Z7117 u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z297 u102 102),Z4769,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1213,(R Z5421 u100 100),Z1213,Z1213⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z6238,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2997 u126 126),(R (R Z7435 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z496,Z4987,Z496,Z496⟩,⟨Z1404,(R Z5560 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3454,Z7558,Z3454,Z3454⟩⟩,⟨⟨(R Z719 u80 80),(R Z5167 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5726 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2525 49),Z6616,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3677,Z7745,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4330 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1116,(R Z5321 u84 84),Z1116,Z1116⟩,⟨(R u44 Z1835 44),Z6092,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7239,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z334,(R Z4803 u100 100),Z334,Z334⟩,⟨(R u93 Z1286 93),(R Z5454 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,(R (R Z6300 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3061 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z518,Z5047,Z518,Z518⟩,⟨(R u60 Z1422 60),(R Z5600 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6464 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3500,(R Z7637 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5202 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5764 u100 100) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z6688 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3758,Z7785,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R (R Z4556 u100 100) u102 102),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1148,(R Z5347 u84 84),Z1148,Z1148⟩,⟨Z1948,Z6136,Z1948,Z1948⟩,⟨(R Z2866 u64 64),Z7364,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4837 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1335,(R Z5482 u103 103),Z1335,Z1335⟩,⟨Z2209,(R (R Z6334 u16 16) u80 80),Z2209,Z2209⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7481 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z550,(R (R (R Z5087 u63 63) u84 84) u127 127),Z550,Z550⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5637 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),Z6520,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3560,(R (R Z7666 u64 64) u88 88),Z3560,Z3560⟩⟩,⟨⟨Z926,Z5228,Z926,Z926⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5796 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3823,Z7838,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,(R (R Z5268 u100 100) u102 102),Z991,Z991⟩,⟨Z1733,Z5853,Z1733,Z1733⟩,⟨(R u49 Z2688 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z269,(R (R Z4719 u63 63) u127 127),Z269,Z269⟩,⟨Z1200,(R (R (R (R Z5389 u63 63) u84 84) u102 102) u127 127),Z1200,Z1200⟩,⟨Z2040,Z6192,Z2040,Z2040⟩,⟨(R u113 Z2934 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z470,(R (R Z4942 u84 84) u100 100),Z470,Z470⟩,⟨Z1382,Z5536,Z1382,Z1382⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6384,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3375,Z7517,Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5147 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1492 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z6580,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,Z7718,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4196,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1077 93),Z5299,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6064,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2784 u102 102) u126 126),Z7146,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z308,Z4777,Z308,Z308⟩,⟨Z1217,Z5427,Z1217,Z1217⟩,⟨(R (R Z2082 u100 100) u102 102),Z6256,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u60 Z3009 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z500,(R Z5016 u100 100),Z500,Z500⟩,⟨Z1408,Z5566,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6430,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R Z7572 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z724,(R (R Z5177 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1508 29),Z5732,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),Z6624,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3684,Z7757,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4338 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1127,(R Z5329 u84 84),Z1127,Z1127⟩,⟨(R u109 Z1917 109),Z6106,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2841,(R (R Z7294 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z348 u103 103),Z4809,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1304,(R (R Z5463 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2180,(R (R Z6306 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z530,Z5060,Z530,Z530⟩,⟨Z1427,(R Z5610 u100 100),Z1427,Z1427⟩,⟨(R u45 Z2336 45),(R Z6476 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3508,(R Z7641 u88 88),Z3508,Z3508⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5208,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5770 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6701,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3763,Z7794,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u84 84) u100 100),(R Z4574 u100 100),(R (R (R u68 Z193 68) u84 84) u100 100),(R (R (R u68 Z193 68) u84 84) u100 100)⟩,⟨Z1158,(R Z5358 u84 84),Z1158,Z1158⟩,⟨Z1983,Z6149,Z1983,Z1983⟩,⟨Z2871,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z383,Z4855,Z383,Z383⟩,⟨Z1348,Z5489,Z1348,Z1348⟩,⟨(R Z2236 u108 108),(R (R Z6342 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,(R (R Z7486 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R Z5101 u63 63) u127 127),Z556,Z556⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5646 u63 63) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,⟨Z3569,(R Z7676 u88 88),Z3569,Z3569⟩⟩,⟨⟨(R Z932 u84 84),(R Z5237 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1645,(R Z5803 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2615 113),(R Z6971 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3829,(R Z7842 u64 64),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4016 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,(R Z5278 u102 102),Z998,Z998⟩,⟨Z1737,Z6030,Z1737,Z1737⟩,⟨(R u62 Z2736 62),Z7085,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z281,Z4751,Z281,Z281⟩,⟨Z1205,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1205,Z1205⟩,⟨Z2045,Z6202,Z2045,Z2045⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z478,(R Z4957 u102 102),Z478,Z478⟩,⟨Z1390,(R (R Z5542 u100 100) u102 102),Z1390,Z1390⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6396,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3392,Z7528,Z3392,Z3392⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5153 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5711 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),Z6588,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7722 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4258 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5313 u84 84),Z1095,Z1095⟩,⟨(R u44 Z1820 44),Z6072,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2797,(R (R Z7191 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z315,(R Z4787 u84 84),Z315,Z315⟩,⟨Z1221,(R Z5435 u103 103),Z1221,Z1221⟩,⟨(R u109 Z2110 109),Z6272,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7445 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z504,(R (R (R Z5028 u63 63) u102 102) u127 127),Z504,Z504⟩,⟨Z1412,Z5572,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6440,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,Z7585,Z3465,Z3465⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5186 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5739,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),Z6656,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3703,(R Z7767 u64 64),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4382 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,(R Z5334 u84 84),Z1139,Z1139⟩,⟨Z1936,Z6118,Z1936,Z1936⟩,⟨Z2847,(R (R Z7298 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z352 u103 103),(R Z4816 u100 100),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1317,(R Z5469 u100 100),Z1317,Z1317⟩,⟨(R Z2185 u108 108),(R (R Z6314 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7465 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z541,Z5067,Z541,Z541⟩,⟨(R u60 Z1431 60),(R Z5618 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2356 109),(R Z6488 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3531,(R Z7649 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z883,(R Z5214 u103 103),Z883,Z883⟩,⟨(R u93 Z1590 93),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2586 49),Z6887,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3793,Z7804,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4592 u102 102) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R Z5367 u84 84),Z1167,Z1167⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨Z2878,(R (R Z7403 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z406,(R (R (R Z4867 u63 63) u100 100) u127 127),Z406,Z406⟩,⟨Z1354,(R (R Z5498 u63 63) u127 127),Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z6350,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,Z7490,Z3325,Z3325⟩⟩,⟨⟨Z560,(R (R Z5114 u63 63) u127 127),Z560,Z560⟩,⟨(R u29 Z1474 29),(R Z5666 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6548,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3591,(R (R Z7684 u64 64) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z959,Z5242,Z959,Z959⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5813 u63 63) u102 102) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),Z7004,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z981,(R Z5259 u102 102),Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z244,(R (R (R Z4647 u63 63) u103 103) u127 127),Z244,Z244⟩,⟨Z1192,(R (R Z5375 u84 84) u100 100),Z1192,Z1192⟩,⟨Z2032,(R Z6168 u64 64),Z2032,Z2032⟩,⟨(R Z2891 u88 88),(R (R (R Z7411 u16 16) u80 80) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4888 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z5516,Z1359,Z1359⟩,⟨(R u44 Z2246 44),Z6362,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3333,(R Z7503 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u44 Z569 44),Z5123,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1485 93),(R Z5682 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3617,Z7695,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4119 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1014 u4 4),(R Z5286 u103 103),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R u62 Z2754 62),(R Z7107 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z294,Z4763,Z294,Z294⟩,⟨Z1210,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1210,Z1210⟩,⟨Z2053,Z6224,Z2053,Z2053⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z491,(R (R Z4978 u63 63) u127 127),Z491,Z491⟩,⟨Z1396,(R Z5554 u102 102),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6412,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3422,Z7552,Z3422,Z3422⟩⟩,⟨⟨Z696,(R (R (R Z5164 u63 63) u102 102) u127 127),Z696,Z696⟩,⟨(R u29 Z1501 29),(R Z5719 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6608,Z2522,Z2522⟩,⟨Z3671,Z7736,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,(R (R Z5318 u84 84) u102 102),Z1108,Z1108⟩,⟨(R u44 Z1829 44),Z6086,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7200 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z329,Z4799,Z329,Z329⟩,⟨(R u29 Z1255 29),(R (R Z5442 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2150 44),(R (R Z6294 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z7451 u16 16) u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z510,(R (R Z5041 u63 63) u127 127),Z510,Z510⟩,⟨Z1418,Z5592,Z1418,Z1418⟩,⟨(R u109 Z2328 109),(R Z6456 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,Z7620,Z3495,Z3495⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5198 u84 84) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5757 u100 100) u102 102),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3739,(R Z7775 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4536,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1145 u88 88),(R (R Z5342 u84 84) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1945,Z6130,Z1945,Z1945⟩,⟨Z2859,Z7317,Z2859,Z2859⟩⟩,⟨⟨Z369,(R (R Z4825 u63 63) u127 127),Z369,Z369⟩,⟨Z1329,(R Z5476 u102 102),Z1329,Z1329⟩,⟨(R u44 Z2197 44),(R (R Z6328 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7477 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z546,(R Z5081 u84 84),Z546,Z546⟩,⟨Z1445,(R Z5627 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2386 45),Z6504,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3546,(R Z7661 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z906,Z5223,Z906,Z906⟩,⟨(R Z1627 u16 16),(R (R Z5791 u102 102) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2602 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3816,(R Z7814 u64 64),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),Z5263,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5842 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z7076 u16 16) u80 80),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z263,(R (R Z4691 u63 63) u127 127),Z263,Z263⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2036,Z6180,Z2036,Z2036⟩,⟨(R u113 Z2921 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R (R Z4936 u63 63) u127 127),Z455,Z455⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨(R u44 Z2251 44),Z6378,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3341,(R Z7509 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5140 u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5693,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z6570,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R Z7704 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4175,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5294,Z1065,Z1065⟩,⟨Z1789,(R Z6056 u88 88),Z1789,Z1789⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7127 u64 64),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R Z298 u102 102),Z4770,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1214,(R Z5423 u103 103),Z1214,Z1214⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6242,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7436 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z497,(R (R Z4990 u63 63) u127 127),Z497,Z497⟩,⟨Z1405,(R Z5561 u103 103),Z1405,Z1405⟩,⟨(R u109 Z2315 109),Z6420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3455,(R Z7565 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R Z720 u80 80),(R Z5168 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5727 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),Z6618,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3679,Z7746,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4332 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1117,(R Z5322 u84 84),Z1117,Z1117⟩,⟨Z1871,Z6096,Z1871,Z1871⟩,⟨(R (R Z2838 u103 103) u127 127),Z7242,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z340,(R Z4804 u102 102),Z340,Z340⟩,⟨(R u93 Z1287 93),Z5458,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2170,Z2170⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R Z7456 u16 16) u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z519,(R (R Z5050 u63 63) u127 127),Z519,Z519⟩,⟨Z1424,Z5601,Z1424,Z1424⟩,⟨(R u45 Z2333 45),(R Z6470 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3501,(R Z7638 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5203 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3759,(R Z7786 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),(R (R Z4558 u100 100) u103 103),(R (R (R u68 Z190 68) u84 84) u100 100),(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨Z1149,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1149,Z1149⟩,⟨Z1949,Z6140,Z1949,Z1949⟩,⟨Z2867,Z7386,Z2867,Z2867⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R (R Z4848 u63 63) u127 127),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1341,(R Z5483 u103 103),Z1341,Z1341⟩,⟨Z2231,(R (R Z6336 u16 16) u80 80),Z2231,Z2231⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z551,Z5091,Z551,Z551⟩,⟨(R Z1462 u124 124),Z5638,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2409 109),Z6524,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3563,(R Z7673 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z927,Z5229,Z927,Z927⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5797 u102 102),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3824,(R Z7839 u64 64),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3975,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,(R (R Z5269 u100 100) u103 103),Z993,Z993⟩,⟨Z1734,(R (R Z5856 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2708 113),Z7082,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z270,Z4737,Z270,Z270⟩,⟨Z1202,(R (R Z5392 u84 84) u103 103),Z1202,Z1202⟩,⟨Z2041,Z6196,Z2041,Z2041⟩,⟨(R u113 Z2939 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z471,(R Z4947 u84 84),Z471,Z471⟩,⟨Z1383,Z5537,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6386,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3378,Z7519,Z3378,Z3378⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5148 u100 100) u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z6582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,Z7719,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4251 u63 63) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1082 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1815 u100 100),Z6066,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7148,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z309,(R (R Z4783 u63 63) u127 127),Z309,Z309⟩,⟨Z1218,(R (R Z5430 u63 63) u127 127),Z1218,Z1218⟩,⟨Z2083,Z6258,Z2083,Z2083⟩,⟨Z3019,(R (R Z7442 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z501,(R Z5017 u100 100),Z501,Z501⟩,⟨Z1409,Z5567,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6432,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R Z7575 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z741,Z5178,Z741,Z741⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5733,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2530 49),(R Z6626 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3689,(R Z7758 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4340 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1128,(R (R Z5330 u84 84) u100 100),Z1128,Z1128⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6110 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2843,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4812 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1307,(R (R Z5464 u100 100) u102 102),Z1307,Z1307⟩,⟨Z2182,(R (R Z6308 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7462 u16 16) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z531,(R Z5063 u100 100),Z531,Z531⟩,⟨(R u60 Z1428 60),(R Z5611 u100 100),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6478 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3512,(R (R Z7642 u64 64) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5209,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),Z6704,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3764,(R Z7795 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,(R Z4575 u100 100),Z194,Z194⟩,⟨Z1160,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1160,Z1160⟩,⟨Z1984,Z6150,Z1984,Z1984⟩,⟨Z2872,(R (R Z7400 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u68 Z386 68),(R (R Z4858 u63 63) u127 127),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1349,(R (R Z5493 u63 63) u127 127),Z1349,Z1349⟩,⟨(R Z2237 u108 108),(R (R Z6344 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z557,Z5103,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6538,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3572,(R (R Z7677 u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z933 u84 84),(R Z5238 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5806 u63 63) u102 102) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z6973 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3830,(R Z7845 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4027,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1000,(R Z5279 u102 102),Z1000,Z1000⟩,⟨(R (R Z1759 u100 100) u102 102),Z6034,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 Z2742 62),Z7086,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z284,Z4754,Z284,Z284⟩,⟨Z1206,(R Z5403 u84 84),Z1206,Z1206⟩,⟨Z2046,Z6204,Z2046,Z2046⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z483,Z4961,Z483,Z483⟩,⟨Z1391,(R (R Z5543 u100 100) u103 103),Z1391,Z1391⟩,⟨(R u44 Z2264 44),(R Z6402 u88 88),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3393,Z7533,Z3393,Z3393⟩⟩,⟨⟨Z688,(R (R (R Z5156 u63 63) u100 100) u127 127),Z688,Z688⟩,⟨(R u93 Z1497 93),(R Z5712 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6594,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,Z7727,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4274 u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R Z5314 u84 84),Z1096,Z1096⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨Z2803,(R (R Z7192 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨Z320,(R Z4788 u84 84),Z320,Z320⟩,⟨Z1223,Z5436,Z1223,Z1223⟩,⟨(R u109 Z2116 109),Z6278,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7447 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z506,(R (R (R Z5035 u63 63) u103 103) u127 127),Z506,Z506⟩,⟨Z1413,(R (R Z5576 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6444,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,Z7586,Z3467,Z3467⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5189 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2550 113),Z6660,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3726,(R Z7768 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4388 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R Z5335 u84 84),Z1140,Z1140⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨Z2850,(R (R Z7301 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z353,(R Z4817 u102 102),Z353,Z353⟩,⟨Z1321,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1321,Z1321⟩,⟨(R Z2186 u108 108),(R (R Z6316 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z5068,Z542,Z542⟩,⟨(R u60 Z1432 60),(R Z5619 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2359 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3533,(R (R Z7651 u64 64) u88 88),Z3533,Z3533⟩⟩,⟨⟨Z894,Z5215,Z894,Z894⟩,⟨(R u93 Z1591 93),(R Z5779 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2587 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3794,Z7806,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4608 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1169,(R Z5368 u84 84),Z1169,Z1169⟩,⟨Z1999,Z6160,Z1999,Z1999⟩,⟨Z2880,(R (R Z7405 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z408 1),(R Z4871 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5499,Z1355,Z1355⟩,⟨Z2241,Z6352,Z2241,Z2241⟩,⟨Z3326,Z7492,Z3326,Z3326⟩⟩,⟨⟨Z561,Z5116,Z561,Z561⟩,⟨(R u29 Z1477 29),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6550,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3595,(R (R Z7686 u64 64) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z960,(R (R Z5246 u63 63) u127 127),Z960,Z960⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5819 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u60 Z2646 60),Z7011,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z983 u84 84),(R Z5260 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7071 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z247,(R (R (R Z4648 u63 63) u103 103) u127 127),Z247,Z247⟩,⟨Z1193,(R (R Z5376 u84 84) u100 100),Z1193,Z1193⟩,⟨Z2033,Z6170,Z2033,Z2033⟩,⟨(R Z2892 u88 88),(R (R Z7412 u16 16) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4893 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1360,(R (R Z5520 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u44 Z2247 44),Z6365,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3335,(R Z7506 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z5126 u63 63) u127 127),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1486 93),Z5687,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z6564,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,(R Z7696 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4132,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1015 u4 4),(R Z5287 u103 103),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨Z2757,(R Z7110 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4767 u63 63) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1211,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1211,Z1211⟩,⟨Z2056,(R (R Z6234 u16 16) u80 80),Z2056,Z2056⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z492,Z4980,Z492,Z492⟩,⟨Z1400,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1400,Z1400⟩,⟨(R (R u45 Z2312 45) u61 61),Z6414,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3451,Z7553,Z3451,Z3451⟩⟩,⟨⟨Z714,(R Z5165 u103 103),Z714,Z714⟩,⟨(R u29 Z1502 29),(R Z5720 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6610,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3672,Z7738,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4314,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z5319 u84 84) u103 103),Z1111,Z1111⟩,⟨Z1830,Z6088,Z1830,Z1830⟩,⟨(R Z2835 u127 127),Z7206,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z331,Z4800,Z331,Z331⟩,⟨Z1278,Z5449,Z1278,Z1278⟩,⟨(R u44 Z2151 44),(R (R Z6296 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 Z3056 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z511,Z5043,Z511,Z511⟩,⟨Z1419,Z5593,Z1419,Z1419⟩,⟨Z2329,(R Z6458 u88 88),Z2329,Z2329⟩,⟨Z3496,(R Z7629 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5200 u84 84) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6676,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3741,Z7782,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4551 u63 63) u127 127),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1146,(R (R Z5343 u84 84) u102 102),Z1146,Z1146⟩,⟨Z1946,Z6132,Z1946,Z1946⟩,⟨(R Z2861 u64 64),Z7330,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4827,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1330,(R Z5477 u102 102),Z1330,Z1330⟩,⟨(R u44 Z2198 44),(R (R Z6330 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3310,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z547,(R Z5083 u84 84),Z547,Z547⟩,⟨Z1451,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2393 45),Z6512,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3547,(R Z7662 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z907,Z5224,Z907,Z907⟩,⟨(R Z1628 u64 64),(R (R Z5792 u102 102) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3817,Z7833,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,Z5264,Z988,Z988⟩,⟨Z1712,(R (R Z5846 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R Z7078 u16 16) u80 80),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z265,(R (R Z4705 u63 63) u127 127),Z265,Z265⟩,⟨(R Z1198 u88 88),(R (R Z5385 u84 84) u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2037,Z6182,Z2037,Z2037⟩,⟨(R u113 Z2927 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,(R Z4939 u84 84),Z459,Z459⟩,⟨Z1380,(R (R Z5531 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6380,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3372,Z7513,Z3372,Z3372⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5694,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z6572,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,Z7706,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4187 u63 63) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u93 Z1070 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6060,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R Z2782 u126 126),Z7137,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z299 u102 102),Z4773,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1215,Z5425,Z1215,Z1215⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z6246 u88 88),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2999,(R (R Z7438 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z498,Z5007,Z498,Z498⟩,⟨Z1406,(R Z5562 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6426,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3456,(R Z7567 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5728 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2527 49),Z6620,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3680,(R Z7747 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4334 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,(R Z5323 u84 84),Z1119,Z1119⟩,⟨(R u45 Z1873 45),(R Z6098 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7291 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z343,(R Z4805 u103 103),Z343,Z343⟩,⟨(R u93 Z1292 93),Z5459,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2171,Z2171⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z7457 u16 16) u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z522,(R (R Z5053 u63 63) u127 127),Z522,Z522⟩,⟨Z1425,Z5603,Z1425,Z1425⟩,⟨(R u45 Z2334 45),(R Z6472 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,(R Z7639 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5204 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5768 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,Z6696,Z2574,Z2574⟩,⟨Z3761,Z7787,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),(R (R Z4559 u100 100) u103 103),(R (R (R u68 Z191 68) u84 84) u100 100),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨Z1154,(R (R Z5353 u84 84) u100 100),Z1154,Z1154⟩,⟨Z1950,Z6146,Z1950,Z1950⟩,⟨Z2868,Z7395,Z2868,Z2868⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4851 u103 103),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1344,(R Z5484 u103 103),Z1344,Z1344⟩,⟨Z2233,(R (R Z6340 u16 16) u80 80),Z2233,Z2233⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7484 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z554,(R Z5093 u102 102),Z554,Z554⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5642 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2412 109),Z6528,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,(R Z7674 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R Z930 u84 84),Z5230,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5801 u63 63) u102 102) u127 127),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),(R Z6947 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3826,Z7840,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z994,(R Z5271 u100 100),Z994,Z994⟩,⟨Z1735,(R (R Z5859 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2714 113),(R Z7083 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z275,(R Z4743 u103 103),Z275,Z275⟩,⟨Z1203,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1203,Z1203⟩,⟨Z2042,Z6198,Z2042,Z2042⟩,⟨Z2946,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z472,(R Z4948 u84 84),Z472,Z472⟩,⟨Z1388,Z5538,Z1388,Z1388⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6388,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3382,Z7522,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5149 u100 100) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,Z7720,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4254 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z6068,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7169 u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z310,(R Z4784 u84 84),Z310,Z310⟩,⟨Z1219,Z5432,Z1219,Z1219⟩,⟨(R u45 Z2084 45),Z6260,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3041,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z502,(R (R (R Z5020 u63 63) u100 100) u127 127),Z502,Z502⟩,⟨Z1410,Z5568,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z6434,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R (R Z7577 u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5182 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5737 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2531 49),(R Z6628 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3690,(R Z7762 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4347,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1131,(R (R Z5331 u84 84) u102 102),Z1131,Z1131⟩,⟨Z1931,(R (R Z6112 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2844,(R (R Z7296 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z350 u103 103),Z4814,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1309,(R Z5467 u100 100),Z1309,Z1309⟩,⟨(R Z2183 u108 108),(R (R Z6310 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z536,(R Z5064 u102 102),Z536,Z536⟩,⟨(R u60 Z1429 60),(R Z5613 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2338 45),(R Z6480 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3524,(R Z7643 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5211,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5774 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z6708 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3765,(R Z7796 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4587 u63 63) u100 100) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1164,(R (R Z5364 u84 84) u102 102),Z1164,Z1164⟩,⟨Z1986,Z6152,Z1986,Z1986⟩,⟨Z2874,(R (R Z7401 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u68 Z392 68),(R (R Z4859 u100 100) u102 102),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1352,Z5494,Z1352,Z1352⟩,⟨(R Z2238 u108 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3321,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z558,Z5109,Z558,Z558⟩,⟨(R u29 Z1470 29),Z5658,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2469,Z6540,Z2469,Z2469⟩,⟨Z3575,(R Z7678 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z936,(R Z5239 u103 103),Z936,Z936⟩,⟨(R Z1654 u88 88),(R Z5807 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2617 113),(R Z6974 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3854,(R Z7847 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4035,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,(R Z5280 u102 102),Z1002,Z1002⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6042 u16 16) u80 80),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 Z2748 62),Z7089,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z285,Z4757,Z285,Z285⟩,⟨Z1207,(R Z5404 u84 84),Z1207,Z1207⟩,⟨Z2048,Z6210,Z2048,Z2048⟩,⟨(R u60 Z2962 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z486,Z4962,Z486,Z486⟩,⟨Z1393,(R Z5545 u100 100),Z1393,Z1393⟩,⟨(R u45 Z2297 45),(R Z6404 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3395,Z7534,Z3395,Z3395⟩⟩,⟨⟨Z689,(R Z5159 u102 102),Z689,Z689⟩,⟨(R u93 Z1498 93),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),Z6596,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,Z7730,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4275 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5315 u84 84),Z1102,Z1102⟩,⟨(R u44 Z1823 44),Z6080,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2810,(R (R Z7193 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z321,(R (R Z4789 u84 84) u100 100),Z321,Z321⟩,⟨Z1224,Z5437,Z1224,Z1224⟩,⟨(R u109 Z2121 109),Z6282,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7448 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z507,Z5036,Z507,Z507⟩,⟨Z1414,Z5577,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R Z6448 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R Z7587 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z750,(R Z5194 u84 84),Z750,Z750⟩,⟨(R u93 Z1531 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),Z6664,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,Z7772,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4392 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5339 u63 63) u84 84) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R Z6122 u88 88),Z1940,Z1940⟩,⟨Z2852,(R (R Z7302 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z356,Z4819,Z356,Z356⟩,⟨Z1322,(R (R Z5473 u102 102) u103 103),Z1322,Z1322⟩,⟨Z2187,(R (R Z6318 u16 16) u80 80),Z2187,Z2187⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z543,(R (R Z5072 u63 63) u127 127),Z543,Z543⟩,⟨(R u60 Z1433 60),(R Z5621 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2362 109),Z6496,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3534,(R Z7654 u88 88),Z3534,Z3534⟩⟩,⟨⟨Z900,Z5216,Z900,Z900⟩,⟨(R u93 Z1593 93),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3810,(R Z7807 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1170,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1170,Z1170⟩,⟨Z2001,Z6162,Z2001,Z2001⟩,⟨Z2883,(R (R Z7406 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4875 u63 63) u102 102) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z5502 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u44 Z2243 44),(R Z6354 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3327,Z7495,Z3327,Z3327⟩⟩,⟨⟨Z562,(R Z5117 u100 100),Z562,Z562⟩,⟨(R u29 Z1480 29),(R Z5675 u102 102),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2485 u80 80),Z6552,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,(R (R Z7687 u64 64) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z962,(R Z5248 u100 100),Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2647,(R (R Z7038 u16 16) u80 80),Z2647,Z2647⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26601 ok26601)
