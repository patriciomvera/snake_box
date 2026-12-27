import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s31070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 936857584076898324) (lf 57349)) (node (lf 10551960982613777399822) (lf 109960827043856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 138550143057966) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 17180262427) (lf 1990819) (lf 1990819))) (node (node (lf 1122313) (lf 954870333050617872) (lf 108864805060676) (lf 1122313)) (node (lf 3154485291) (lf 7822320290746845429784) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013063) (lf 15033172044) (lf 119311039013063) (lf 119311039013063)) (node (lf 68726792429645) (lf 1062977065811017832) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1187857) (lf 864785690951942188) (lf 1107999868683468838) (lf 1187857)) (node (lf 16308920467) (lf 1008892084881047580) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 17181138956) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072827) (lf 891787497708060680) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301523) (lf 15033720928) (lf 1153040265016705092) (lf 87421443301523)) (node (lf 12416639129) (lf 7822230229749414133804) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 16846094424) (lf 6510321749) (lf 6510321749)) (node (lf 3490077) (lf 140748628738060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3539297) (lf 936839992024809494) (lf 1335431)) (node (lf 1351717) (lf 702645109988229144) (lf 1351717) (lf 1351717)) (node (lf 140750441922744) (lf 1135006070466002996) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 138002669535300) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 83567984533528) (lf 14497218648) (lf 84122371432581)) (node (lf 59926403915789) (lf 7084261378811794538524) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 16845438984) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960495) (lf 140754334629998) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422740499) (lf 11677319203) (lf 114362497417264) (lf 3422740499)) (node (lf 134702322573461) (lf 7379481342685233922078) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577667223) (lf 1107970730014720014) (lf 16577667223) (lf 16577667223)) (node (lf 210014640652382) (lf 936857583271591944) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6715326495144419672198) (lf 83572547584016) (lf 8707836089169320017990) (lf 6715326495144419672198)) (node (lf 1548443) (lf 954857684640301100) (lf 1548443) (lf 1548443)) (node (lf 1135030266232471708) (lf 882795697320525860) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3227943) (lf 1071984262045827084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3162487) (lf 129753378816036) (lf 2483200005)) (node (lf 56628003266567) (lf 7084324427007554584600) (lf 56628003266567) (lf 56628003266567)) (node (lf 97926681115941660810297348) (lf 12214452278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 972886381565771846) (lf 7986798663) (lf 7986798663))) (node (node (lf 909820593553129611) (lf 864776894858919964) (lf 130857722298476) (lf 909820593553129611)) (node (lf 61026049777679) (lf 6641611578635998052380) (lf 61026049777679) (lf 61026049777679)) (node (lf 15034097864) (lf 1130533257969762312) (lf 15034097864) (lf 15034097864)) (node (lf 202317388120112) (lf 936830095480487944) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 83418980732527781374738436) (lf 12214362166) (lf 140753326932016) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 864777994974527518) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549287205720621080) (lf 137998776008726) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3293443) (lf 1153040260990173192) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462613) (lf 7084261372214724771856) (lf 1071984268622545000) (lf 101715094462613)) (node (lf 8389140541) (lf 810743595673223214) (lf 8389140541) (lf 8389140541)) (node (lf 193520556802136) (lf 1130512369261789222) (lf 193520556802136) (lf 193520556802136)) (node (lf 3424565) (lf 1044913185855242254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 14496235568) (lf 2617368583)) (node (lf 11208532105) (lf 7084360455804573614104) (lf 11208532105) (lf 11208532105)) (node (lf 15503777927) (lf 1135012667535769664) (lf 15503777927) (lf 15503777927)) (node (lf 15638257865) (lf 138004280246376) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863667727) (lf 878301993499017246) (lf 9002902910864219226148) (lf 43433863667727)) (node (lf 4362477615) (lf 100066027552796) (lf 4362477615) (lf 4362477615)) (node (lf 64327135158293) (lf 10402267148) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 129751499767816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136283269) (lf 116561319460940) (lf 1153052358839484472) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 1134993975838097438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 11141341222) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 12348489740) (lf 3244303) (lf 3244303))) (node (node (lf 1286299) (lf 6715398548333900709904) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 9298023799943902789678) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 138001057775664) (lf 843843) (lf 843843)) (node (lf 3293509) (lf 9932505108) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 1107999867475509268) (lf 155655)) (node (lf 999886538786652302) (lf 9664315408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568176) (lf 864790089602433076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 891813891691561016) (lf 7852597349) (lf 7852597349))) (node (node (lf 40133852274697) (lf 734172511369134104) (lf 129755526299716) (lf 40133852274697)) (node (lf 15772000427) (lf 10201169944) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 1135023662652096590) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554371817700) (lf 1099005862830047336) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175837705) (lf 107213927071788) (lf 1153052357631524902) (lf 26939175837705)) (node (lf 64324987412501) (lf 123155772080156) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 738675560569667598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436585662906428) (lf 1062924286098276360) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615985504407) (lf 16912449603) (lf 8781713136357328388164) (lf 100615985504407)) (node (lf 12953526425) (lf 7084369473998944649260) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 16846258284) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 127550328537100) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3342691) (lf 1107967979624464406) (lf 1597579)) (node (lf 10773348927598900822020) (lf 6346391613663047041048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 138550545711156) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 954852741401444376) (lf 16376266868) (lf 110511187370117)) (node (lf 103365704237220) (lf 7822131141761518780444) (lf 103365704237220) (lf 103365704237220)) (node (lf 5302231115) (lf 85221278351368) (lf 5302231115) (lf 5302231115)) (node (lf 16040935654) (lf 114358336192520) (lf 16040935654) (lf 16040935654))) (node (node (lf 14161191059) (lf 98966985867316) (lf 140750776483888) (lf 14161191059)) (node (lf 134702591025317) (lf 95668115193886) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621060294) (lf 747682760227078164) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17249042656) (lf 8781541966586139164680) (lf 17249042656) (lf 17249042656))) (node (node (lf 48929945346069) (lf 6420169578360718196752) (lf 8781695123058330501190) (lf 48929945346069)) (node (lf 1564827) (lf 954857684640317484) (lf 1564827) (lf 1564827)) (node (lf 778319) (lf 1130522264732368932) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 9529851918) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11140464678) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 94568200896536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276696404162) (lf 123157516910646) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 1062958374113345606) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 89620667285532) (lf 135255903092846) (lf 42334217707533)) (node (lf 96218744414351) (lf 783712102304301084) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329702032) (lf 1130537656016338952) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986896947) (lf 6124994647185017716744) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108257235091) (lf 954868679756505152) (lf 8707746009480191049784) (lf 117108257235091)) (node (lf 65424633258007) (lf 9298023791147809767454) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272265) (lf 891797948437413910) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 8781713103371979554824) (lf 3514795) (lf 3514795))) (node (node (lf 119307280490633) (lf 6420241635954756255760) (lf 1099008065410072684) (lf 119307280490633)) (node (lf 4094009373) (lf 7084369475098456277038) (lf 4094009373) (lf 4094009373)) (node (lf 123709890961617) (lf 1130522264866586662) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 8707691943194918322190) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 16375513136) (lf 4765048839)) (node (lf 15637733513) (lf 98966247473176) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 138551351017536) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 134154378502260) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 89620801503262) (lf 114360349753382) (lf 96216999387275)) (node (lf 3288702993) (lf 7822284264148849655836) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 108862053597196) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664330421) (lf 17180983304) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230218758660702340) (lf 138549404860492) (lf 8707755023276515573828) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 138549069316126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 12349300792) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 14496235532) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 783705505234534416) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 954858784151928878) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 138001997414448) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 13959856148) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 13959872534) (lf 77978150488493595035746308)) (node (lf 303139) (lf 138548129792016) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 7822320306140008218676) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 1130533261190987832) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143286557491204) (lf 774708756306296856) (lf 17181474884) (lf 9740205143286557491204)) (node (lf 1417261) (lf 1134990677303214104) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 123159530176596) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598572) (lf 1071986464089030764) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114358941237384) (lf 13087637548) (lf 140749836845104) (lf 114358941237384)) (node (lf 64324987297813) (lf 6641602572536254922782) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 891797947900542990) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653533) (lf 936849886690082824) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282175639) (lf 6346364587667236257808) (lf 1153055658179723332) (lf 12282175639)) (node (lf 499739) (lf 100067101294636) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 16510050422) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 114362497417228) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1062963871335940118) (lf 1089541)) (node (lf 15369347237) (lf 7084261376612771282968) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455))) (node (node (lf 13490069641) (lf 13087473688) (lf 129756868477016) (lf 13490069641)) (node (lf 1062952877763674276) (lf 6641602571436743295004) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 1130511267736879112) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040902830) (lf 6051171642093026263048) (lf 16040902830) (lf 16040902830))) (node (node (lf 1220629) (lf 1008905279020367907) (lf 130855843250224) (lf 1220629)) (node (lf 134702322458773) (lf 810734799445983262) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568620961942) (lf 891797948303196180) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17248813248) (lf 1044949471886901256) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759285257) (lf 702640711807500304) (lf 1153051260267364422) (lf 31337759285257)) (node (lf 2056371) (lf 116559775957036) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 118756785979406) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 129753513033766) (lf 13221798021)) (node (lf 15503581351) (lf 7084333434206809341976) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 105558351380544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1098987171132375110) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017446539126980612) (lf 954870333855924252) (lf 17181884534) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 9297942725255005323292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1745107) (lf 85221680726028) (lf 1745107) (lf 1745107)) (node (lf 16577880275) (lf 91268592222216) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339658901) (lf 109964249628744) (lf 1153030368606601272) (lf 99516339658901)) (node (lf 101717107859607) (lf 9298059819944828796958) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 1044920335768289302) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 1153052355618258952) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 7379472327789397770256) (lf 9003074076237361938520) (lf 972861642219094152)) (node (lf 12953559213) (lf 8264961095818015064110) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 1130533259983028262) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 1062963870799069198) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 774698305241579536) (lf 108863999754296) (lf 13355786375)) (node (lf 15637880969) (lf 8264961083723387158552) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 116561655005256) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 17181573275) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911371) (lf 10603749406) (lf 8707691956389057855526) (lf 96217938911371)) (node (lf 3691421747) (lf 7822320292945868685340) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530437) (lf 138003205521420) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513849524) (lf 8781388844198808289288) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 17044108140563) (lf 1335374) (lf 1044949475913433156) (lf 17044108140563)) (node (lf 31339772813337) (lf 783720898397323308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826971) (lf 16845930564) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 16509747212) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663780156267462668) (lf 810727102998806544) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 954858784151945262) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 127553751547952) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 134150351650836) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 135249997512726) (lf 1335429)) (node (lf 1351843) (lf 6715317487938654404632) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 12080218164) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 140754334187576) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907719) (lf 810737553325326360) (lf 129755660517446) (lf 9731907719)) (node (lf 59926403964941) (lf 138548666662936) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 698136016694919176) (lf 128107668971721) (lf 128107668971721)) (node (lf 909391) (lf 1130537662861443182) (lf 909391) (lf 909391))) (node (node (lf 13959831688) (lf 900827139535339566) (lf 1044942872669356080) (lf 13959831688)) (node (lf 101716973740197) (lf 94568603549726) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967054535) (lf 1062934733740933134) (lf 14967054535) (lf 14967054535)) (node (lf 9445872513900345131196) (lf 8560172030501967134728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985488007) (lf 7084234350616960499728) (lf 1071971073811923014) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 8265006130714777223212) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101304989) (lf 2097403) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 129756331606028) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 101166076067876) (lf 4630585349)) (node (lf 99517413499013) (lf 86871619387416) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 1008906378532192310) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274535) (lf 140750642962500) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 783715955829489692) (lf 129757942218856) (lf 2885787659)) (node (lf 26941189316623) (lf 774704903049543708) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339946054) (lf 138002669043720) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449944113) (lf 81372987424776) (lf 7449944113) (lf 7449944113))) (node (node (lf 46731190542357) (lf 864791194952532022) (lf 1062968266563715120) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 9297969747952281223198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 1098963531162615828) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 1107999866670202888) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988180) (lf 9297861653864642740240) (lf 1071975472529522776) (lf 10330573028832560988180)) (node (lf 9224227824150015983770) (lf 138550008840236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348696) (lf 137999849750566) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244337) (lf 17181032462) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3506557) (lf 12348489776) (lf 1543577607)) (node (lf 100617059360903) (lf 8264925054926368129048) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 1135012667535753280) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 140754334302278) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 1134992876326379548) (lf 8707691955289546227748) (lf 43433863553039)) (node (lf 35737416622125) (lf 7084369465202851627036) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 2056204) (lf 1728659) (lf 1728659)) (node (lf 68727329415253) (lf 108860778528776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136316053) (lf 10939383884) (lf 1098992670636671032) (lf 117110136316053)) (node (lf 135801968418967) (lf 1134993975838081054) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 1130538756467507222) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 9932275724) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850651272) (lf 8264916043329066860560) (lf 1153055660595642472) (lf 972878684850651272)) (node (lf 12685058205) (lf 864786791201767470) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214430691536) (lf 1107976778201088038) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522881) (lf 9076870019049658892302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 878300893047848976) (lf 129754720993336) (lf 11208417415)) (node (lf 1044936279761125512) (lf 864774696573861912) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 639052) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389501035) (lf 1071975468972752984) (lf 8389501035) (lf 8389501035))) (node (node (lf 783705509597364358) (lf 878297596391964716) (lf 972891879862108198) (lf 783705509597364358)) (node (lf 12148170899) (lf 1008892084881031196) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 130852286480396) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684411689229664310) (lf 936839991085285384) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 84022336846697872777953286) (lf 14228414548) (lf 1107999870696734788) (lf 84022336846697872777953286)) (node (lf 12416639157) (lf 9297942734051098345516) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 1704091) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 114360215437324) (lf 3375389) (lf 3375389))) (node (node (lf 120958896808090) (lf 864770298393133072) (lf 120958896808090) (lf 120958896808090)) (node (lf 12953575607) (lf 8265096203806836424750) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 130852286480432) (lf 1990891) (lf 1990891)) (node (lf 3457359) (lf 936839991890591764) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3375445) (lf 972891878654148628) (lf 90117)) (node (lf 86441664369572064459407374) (lf 1008885487811264528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 819754093462863924) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 17181925424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13745036271623) (lf 10939924496) (lf 13960249412) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 109961363914776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 1135030259721961548) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 1130533264412213352) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 900827139401121836) (lf 8707836071577133973542) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 10469621788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 698140415144149006) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056435) (lf 114358336487432) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834835) (lf 15033172035) (lf 8707908145663846449220) (lf 100615582834835)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 15570526312) (lf 6510321741) (lf 6510321741)) (node (lf 3522845) (lf 107756703318028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3162467) (lf 828744798566744086) (lf 1597575)) (node (lf 10773132750418740527108) (lf 8264843990133075312664) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441906360) (lf 116560312827956) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 972885282054144068) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907717) (lf 107212584878104) (lf 15570960488) (lf 9731907717)) (node (lf 90673421238059478307651620) (lf 7379409283991684235292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560226109437932765320) (lf 738675560167014408) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927759) (lf 140753998405750) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570224147) (lf 11678277678) (lf 972886377069330480) (lf 5570224147)) (node (lf 103916265447589) (lf 783713201681711134) (lf 103916265447589) (lf 103916265447589)) (node (lf 14161600663) (lf 10403086356) (lf 14161600663) (lf 14161600663)) (node (lf 210014640521278) (lf 7969885227341442498568) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1253401) (lf 9297843639466133225488) (lf 8781623065464292442182) (lf 1253401)) (node (lf 2056381) (lf 1008900880974053420) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 891802896575283236) (lf 6510338127) (lf 6510338127)) (node (lf 3260711) (lf 936831195394785294) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3211639) (lf 134151425392676) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 774702703892070424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 1135007169977630774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 1130522267014070342) (lf 7986798631) (lf 7986798631))) (node (node (lf 42333143932939) (lf 89620667269148) (lf 134156257230956) (lf 42333143932939)) (node (lf 91277957880799342247591950) (lf 6715398554930970476572) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 123159329702032) (lf 1071941932593037320) (lf 123159329702032) (lf 123159329702032)) (node (lf 7986913395) (lf 8707529810309797806088) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840614172431630340) (lf 13087719478) (lf 140753461166128) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 864777995108745246) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272277) (lf 1130504671606538262) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 8707908112678497615880) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507029) (lf 7379409277394614468624) (lf 1099005866386817128) (lf 119307280507029)) (node (lf 4094074925) (lf 7822230230848925761582) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 114360350629926) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359031) (lf 1071934784022118414) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 15570108464) (lf 4764852231)) (node (lf 15637733541) (lf 7379508360984463310872) (lf 15637733541) (lf 15637733541)) (node (lf 1035937878814244998) (lf 116561118134336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241481) (lf 138004548681836) (lf 15638241481) (lf 15638241481))) (node (node (lf 81604190059559036492267526) (lf 864780749256523806) (lf 8707836070477622345764) (lf 81604190059559036492267526)) (node (lf 3288719377) (lf 9297978754052024352796) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610181) (lf 16844718092) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 130851011411976) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6641530511650192507012) (lf 123156241842252) (lf 936857587298123844) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 116558836432926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 16845684774) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 13153894412) (lf 3408145) (lf 3408145))) (node (node (lf 1302683) (lf 7084333429808762830864) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 900815588220796974) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 107762541953072) (lf 942147) (lf 942147)) (node (lf 3342661) (lf 101165002326036) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286727) (lf 3359067) (lf 10066722838) (lf 286727)) (node (lf 999903581552459926) (lf 1134986279256702992) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 864790089736650804) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 114361558589496) (lf 7047258181) (lf 7047258181))) (node (node (lf 9739988966106397196292) (lf 878287699444989976) (lf 130855037943876) (lf 9739988966106397196292)) (node (lf 11745452171) (lf 1134990677303197720) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 15033172046) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 1108013062084804712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1225005488064806924) (lf 954870334929666092) (lf 114361557778480) (lf 1225005488064806924)) (node (lf 31339638464533) (lf 9298167905236374257692) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117540287063797563540) (lf 747682759824424974) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436585126035516) (lf 1071931485487235080) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10671562903) (lf 16913031292) (lf 9003074065242245660740) (lf 10671562903)) (node (lf 864792845495992472) (lf 819749695416352812) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389369941) (lf 15973179502) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 134148203610124) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3178857) (lf 140747555078166) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 6420178589958019465240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 864791189114060854) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004101) (lf 954870333587488792) (lf 16510484598) (lf 13490004101)) (node (lf 1062952877763674276) (lf 8264852999531353325596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 137997836484616) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 1062924286097981448) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013723795) (lf 107214463926324) (lf 118761215164464) (lf 12013723795)) (node (lf 134702591025301) (lf 9297942726354516951070) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917878626533526) (lf 1130494775867523092) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17249042624) (lf 9002902895471056437256) (lf 17249042624) (lf 17249042624))) (node (node (lf 31337759301641) (lf 6641530507245635469328) (lf 1153049061244076102) (lf 31337759301641)) (node (lf 2056383) (lf 1008900880974069804) (lf 2056383) (lf 2056383)) (node (lf 6375989279) (lf 1044925283906158628) (lf 6375989279) (lf 6375989279)) (node (lf 3375405) (lf 107761669537806) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 107763280150566) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 9297933715856727310360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954873085387358340) (lf 9298167919530025418806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 1130533262130511942) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888517) (lf 85767142006812) (lf 17181818990) (lf 24740957888517)) (node (lf 131403384938639) (lf 7822203199355556839452) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329702032) (lf 1130538755527983112) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577896691) (lf 7305586267904576503816) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 12886237248) (lf 1153029269094957112) (lf 99516339626131)) (node (lf 65424633159703) (lf 900806791993557022) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272217) (lf 1130512368188047382) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 9003074032256896827400) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007061) (lf 6641602564839673528336) (lf 1108016364176457838) (lf 119309428007061)) (node (lf 8389107757) (lf 819750794793762862) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 1044926383417786406) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391803) (lf 1153022669206519822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 878285499884830736) (lf 16509747248) (lf 9597689991)) (node (lf 12416491657) (lf 9297969744653746339864) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 109956397891656) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 138005085552756) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 86866653634590) (lf 1044926379994775590) (lf 87420906365063)) (node (lf 4362477585) (lf 8265006121918684200988) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632900) (lf 138001997414412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134705544077493) (lf 6125057697579801018376) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230220957683957892) (lf 138546787221571) (lf 8781541999571487998020) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 6641611587432091074604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 16845832248) (lf 1827027) (lf 1827027)) (node (lf 3326229) (lf 15838576652) (lf 3326229) (lf 3326229))) (node (node (lf 10478164980977407000588) (lf 95667175669776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 532543) (lf 1008901980485681198) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 13959913520) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 118757188632596) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 118757322850326) (lf 1106053)) (node (lf 319523) (lf 5829873772398985314328) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 109963242962996) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 1071957876786708536) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143287027277830) (lf 878296495538143256) (lf 13960265798) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 116558433779736) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 138552693194836) (lf 128107668906181) (lf 128107668906181)) (node (lf 138554371768492) (lf 1130534364192292972) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 114358941237384) (lf 1135014320024813612) (lf 891820483057057840) (lf 114358941237384)) (node (lf 93089501971846011145191444) (lf 7084324430306089467934) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 114359612325902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224653501) (lf 7305793433487435923464) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100615985488019) (lf 6420151563962208682000) (lf 972891882009591878) (lf 100615985488019)) (node (lf 516147) (lf 864785691555921964) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 16846340214) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 1062958370958917644) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1098992668354969622) (lf 872488965)) (node (lf 12148056197) (lf 711652309108768792) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 105565330604086) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 734173611149213724) (lf 130856380121176) (lf 13490135177)) (node (lf 129754989961380) (lf 6715389547731715719196) (lf 129754989961380) (lf 129754989961380)) (node (lf 12249052438445024641036) (lf 891797947497889800) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131407344877742) (lf 6124958618387998687240) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944596496403) (lf 12080930868) (lf 134154378182704) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 810734799580200990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568218308758) (lf 114359612375060) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141304157438144) (lf 1062963870396416008) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945329673) (lf 702640711941718032) (lf 1153052359779008582) (lf 48929945329673)) (node (lf 1400987) (lf 9298113870836938735660) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1098968479434702884) (lf 1826975) (lf 1826975)) (node (lf 3506479) (lf 129751902421006) (lf 3506479) (lf 3506479)))) (node (node (node (lf 882795696851320965) (lf 3416479) (lf 130853024677926) (lf 882795696851320965)) (node (lf 12282290311) (lf 783709903146827800) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 954868679756578880) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1130537660177088582) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 10940022812) (lf 1153012775078117412) (lf 1171471)) (node (lf 1071961176664260750) (lf 7379508363183486566428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 85222083428364) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 9127198728) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525703317) (lf 109964249645128) (lf 972891881070067768) (lf 117108525703317)) (node (lf 135802102669479) (lf 86866653708318) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307448473) (lf 1071941933532561430) (lf 119311307448473) (lf 119311307448473)) (node (lf 3260681) (lf 9529573388) (lf 3260681) (lf 3260681))) (node (node (lf 972878684850667668) (lf 774698305845559312) (lf 8781713156148537688168) (lf 972878684850667668)) (node (lf 12953559197) (lf 100067235512366) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 1071947981182058534) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 1071971070053826574) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 878296495001272336) (lf 13960151096) (lf 10134610055)) (node (lf 101166211170440) (lf 100065759117336) (lf 101166211170440) (lf 101166211170440)) (node (lf 57730333745221) (lf 9298113886230101524552) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 17181925584) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 13087522846) (lf 1153022670817132582) (lf 96217938911367)) (node (lf 7717969971) (lf 109961632350236) (lf 7717969971) (lf 7717969971)) (node (lf 134704738771155) (lf 127553751547916) (lf 134704738771155) (lf 134704738771155)) (node (lf 1103514964915290292) (lf 9002749773083725561864) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650343447) (lf 639043) (lf 1062963874422947908) (lf 30238650343447)) (node (lf 35737953558553) (lf 7822203208151649861676) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 13288128539) (lf 1728715) (lf 1728715)) (node (lf 3326231) (lf 828752495148040204) (lf 3326231) (lf 3326231))) (node (node (lf 103364630364308) (lf 7822230214356251344912) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228243487) (lf 1008901980485697582) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 138004279394352) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 135249863294996) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 17181098006) (lf 1597573)) (node (lf 1368227) (lf 7084252369413516525592) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1135006070465986612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 891820488761327684) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499207) (lf 819738699561877528) (lf 130855172161606) (lf 110510650499207)) (node (lf 26941055082509) (lf 6346391615862070296604) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013001) (lf 698139315229851656) (lf 119311039013001) (lf 119311039013001)) (node (lf 909359) (lf 1108016360619688046) (lf 909359) (lf 909359))) (node (node (lf 1543675923) (lf 107214061273134) (lf 1062957271447273520) (lf 1543675923)) (node (lf 101716973740181) (lf 9297933719155262193694) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967054487) (lf 1071941932995690510) (lf 14967054487) (lf 14967054487)) (node (lf 9445872513900345000124) (lf 8707745983091911983112) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10671546503) (lf 684626313297985552) (lf 1098992671576195142) (lf 10671546503)) (node (lf 1564861) (lf 105564659515436) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 90170355744804) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 130855843250188) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 107763145932836) (lf 1409392645)) (node (lf 125905692565637) (lf 9297870665461944008728) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412128261) (lf 12214435894) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986864231) (lf 140754334285892) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 130857453863016) (lf 11476787339)) (node (lf 61026184060967) (lf 7822194192156302082076) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423038629232654) (lf 1130522262853320712) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7315726385) (lf 6051198663690790535176) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801155093) (lf 900827140072210486) (lf 1062977062656868400) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 819741998834958366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972287513) (lf 10066550806) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 8560262102494514708488) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560988168) (lf 6346391609265000529936) (lf 1098997070293794904) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 6715425586424339398702) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 882796796832153638) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195187) (lf 8781388847497343172622) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 13153894448) (lf 2617319431)) (node (lf 127005875364007) (lf 95667712540696) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 954868679756595264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 118761215713368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 774708756708950046) (lf 1153022670682914852) (lf 25840603750411)) (node (lf 26941189365777) (lf 819740899189112860) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 90170355646476) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 13959757832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626117) (lf 5235114051) (lf 1107999869891428408) (lf 99516339626117)) (node (lf 135802505322663) (lf 954849988058923038) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 11006148635) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 11006148620) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 94567664025616) (lf 1153052362329145452) (lf 1269787)) (node (lf 16980091061) (lf 7822284274044454305838) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1130538757541249062) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 82473304375316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 134152767569976) (lf 13355901063)) (node (lf 127555698213000) (lf 8265006119719660945432) (lf 127555698213000) (lf 127555698213000)) (node (lf 114912455614661) (lf 1008922871206674508) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389501005) (lf 1130534362850115672) (lf 8389501005) (lf 8389501005))) (node (node (lf 783713206245908618) (lf 810742501865848876) (lf 1062963872409681958) (lf 783713206245908618)) (node (lf 16308936883) (lf 10469605404) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 138004682096652) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880247) (lf 8707610875103090622472) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256632915856673923090) (lf 14227767363) (lf 8560262135479863541828) (lf 10256632915856673923090)) (node (lf 101717107974297) (lf 7084360466799689891884) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 2056400) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 1098968476816801804) (lf 3391773) (lf 3391773))) (node (node (lf 1302559) (lf 105562780467216) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 116559910174766) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 138004682096688) (lf 1925315) (lf 1925315)) (node (lf 3539279) (lf 140747420860436) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 1044949472692207636) (lf 548869)) (node (lf 105014031999119) (lf 9664299024) (lf 105014031999119) (lf 105014031999119)) (node (lf 864796144030826654) (lf 8264961099116549947444) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 882806692436803640) (lf 1876069) (lf 1876069))) (node (node (lf 40133315338247) (lf 9664225296) (lf 118760409858116) (lf 40133315338247)) (node (lf 11745468587) (lf 83568118824984) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 16912449612) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 1071984265065775208) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854093) (lf 94568939356204) (lf 8781695105466144456742) (lf 26939175854093)) (node (lf 1482805) (lf 116558702215196) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1130485979371716622) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056427) (lf 972852292208689160) (lf 2056427) (lf 2056427))) (node (node (lf 10268893331) (lf 15033983072) (lf 8781695121958818873412) (lf 10268893331)) (node (lf 106115288703129) (lf 98967589650476) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 16846225512) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 108856349163532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3195235) (lf 882787994900496406) (lf 1204363)) (node (lf 10773348927599370608674) (lf 85772107743256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130522266879852612) (lf 15906676933) (lf 15906676933))) (node (node (lf 110510650499205) (lf 83568118751256) (lf 15839395948) (lf 110510650499205)) (node (lf 90673421238059478307651596) (lf 711654508132024348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 747682759421771784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927727) (lf 9126903816) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 11677491246) (lf 1044943972181000240) (lf 10134659219)) (node (lf 103916265447573) (lf 783713201815928862) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966907031) (lf 16845537300) (lf 14966907031) (lf 14966907031)) (node (lf 210014103650366) (lf 8560181037701221892104) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 13745439023113) (lf 5829873768000938803216) (lf 1153040265150922822) (lf 13745439023113)) (node (lf 1564851) (lf 11543347244) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 1130512369127571492) (lf 794719) (lf 794719)) (node (lf 3309863) (lf 8781325797102559870990) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 135250937036836) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 774702704026288152) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125908377215173) (lf 8265096208204882935862) (lf 125908377215173) (lf 125908377215173)) (node (lf 6912794663) (lf 1044943975603830854) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 85767007789084) (lf 135255768875116) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 7084333436405832597532) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027391120) (lf 1130534357481406472) (lf 14027391120) (lf 14027391120)) (node (lf 7852679251) (lf 8781316786604770230280) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 105558217089088) (lf 140753863868464) (lf 86321931657363)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368585) (lf 882790749182656534) (lf 14564368585) (lf 14564368585)) (node (lf 3416479) (lf 8781695088973470040072) (lf 3416479) (lf 3416479))) (node (node (lf 119307280507017) (lf 711647911062257680) (lf 1108013065641574504) (lf 119307280507017)) (node (lf 4094074909) (lf 98967723868206) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 138002669289510) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408183) (lf 140747018207246) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 15838576688) (lf 2617434119)) (node (lf 12416508041) (lf 810731501045317656) (lf 12416508041) (lf 12416508041)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 130855843618926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723237347941498886) (lf 89620801486878) (lf 1153051257985663012) (lf 81605370723237347941498886)) (node (lf 35737416605713) (lf 864776895462899740) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 101165472088076) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 134149546344456) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822122132367603810436) (lf 622659) (lf 7969885260326791331908) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 123155906297886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1269808) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 13288128524) (lf 3457297) (lf 3457297))) (node (node (lf 1269907) (lf 7379481334988652527632) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 109962840309806) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 138001863180336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 107762072190996) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3391835) (lf 101165136543766) (lf 548871)) (node (lf 999903581552459918) (lf 116557896908816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 8265006135112823734324) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 138002669436984) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760533807327459983364) (lf 711652308504789016) (lf 134153572876356) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 954846689524039704) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 1135030259721961550) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307833233580) (lf 1130538761970434152) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059465) (lf 11543085091) (lf 1062950674377408560) (lf 114908697059465)) (node (lf 64325255864357) (lf 138548935098396) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 85221681004558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088509751603462204) (lf 1098953083654111240) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 100615582834823) (lf 5756068777307456864272) (lf 1153051260133146692) (lf 100615582834823)) (node (lf 516157) (lf 7822239236948668891180) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 16846274670) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 17180262412) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3211625) (lf 936849887629606934) (lf 1597587)) (node (lf 12148121765) (lf 6641539518842936737816) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 864791189248278582) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845))) (node (node (lf 10268844169) (lf 10939990040) (lf 2097360) (lf 10268844169)) (node (lf 129753983303844) (lf 86871887822876) (lf 129753983303844) (lf 129753983303844)) (node (lf 128656485138570) (lf 828747552714588168) (lf 128656485138570) (lf 128656485138570)) (node (lf 131407344877742) (lf 5460875831733246869512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 98961281540148) (lf 127557308317744) (lf 14161207443)) (node (lf 103915996881045) (lf 7084360459103108497438) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568621060246) (lf 137998641790996) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 141304157438144) (lf 1153030365385375752) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945346057) (lf 6715317483540607893520) (lf 8781713137456840015942) (lf 48929945346057)) (node (lf 1466539) (lf 11543363628) (lf 1466539) (lf 1466539)) (node (lf 778271) (lf 1062939682415673380) (lf 778271) (lf 778271)) (node (lf 3457325) (lf 108861181181966) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 108862791794726) (lf 11074183301)) (node (lf 12282355879) (lf 6641611576436974796824) (lf 12282355879) (lf 12282355879)) (node (lf 1026930679425286276) (lf 138550679928886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 1071965573368102982) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932933) (lf 107212853329948) (lf 135256305746036) (lf 42333143932933)) (node (lf 855780147877691534) (lf 8264925057125391384604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 140747891343368) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8707538817509052563464) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 12885450816) (lf 936857586492817464) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 7822320294045380313118) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564270233) (lf 114359612391446) (lf 14564270233) (lf 14564270233)) (node (lf 3383707) (lf 1153051256106614792) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007049) (lf 6715389541134645952528) (lf 8707908156658962727000) (lf 119309428007049)) (node (lf 8389107741) (lf 819750794927980590) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474257) (lf 1130531060959739942) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506491) (lf 936856484162600974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 878287698908119056) (lf 2097200) (lf 10134560903)) (node (lf 15637880997) (lf 7084369463003828371480) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745223) (lf 13422395464) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 135253890130038) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 107212987547678) (lf 1107976775717486630) (lf 96216999387271)) (node (lf 11215908654132681342992) (lf 105563585773596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762089264516544363790356) (lf 13959913484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980628) (lf 7305649318299359805448) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957885309060) (lf 138551552344140) (lf 1153030369411907652) (lf 7822230220957885309060)) (node (lf 1515577) (lf 6715398563727063498796) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 13153894427) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 15972810764) (lf 3162391) (lf 3162391))) (node (node (lf 10478164998020038606868) (lf 7084360451406527102992) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 11677564974) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 16846028848) (lf 1876163) (lf 1876163)) (node (lf 3342663) (lf 129752305074196) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 129752439291926) (lf 1138821)) (node (lf 352291) (lf 6346382606463792283672) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 98961281613876) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205143287027277828) (lf 783709901133471768) (lf 118760544075846) (lf 9740205143287027277828)) (node (lf 59926672416811) (lf 123155503644696) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 138553498501216) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999))) (node (node (lf 13959831694) (lf 878300895061114926) (lf 114362363183152) (lf 13959831694)) (node (lf 93091568025198314593337380) (lf 774706002426953758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352199) (lf 972862741193359374) (lf 14564352199) (lf 14564352199)) (node (lf 139104664527069) (lf 936856483759947784) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546515) (lf 6641512492847125954576) (lf 1044949476047650886) (lf 10671546515)) (node (lf 516139) (lf 864785691690139692) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 2097179) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 1098987168514752524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 8707836062781040951318) (lf 1409359877)) (node (lf 15369412773) (lf 711652309242986520) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 9298023804341949300790) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1107993270875504708) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 878288799225069596) (lf 135254426697816) (lf 7379382255801213173892)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 1130512367248523272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976937) (lf 8707502788712033533960) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465171) (lf 12080144436) (lf 135253889826864) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 8264952079822667284510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 972862741596012564) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1071971069651173384) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846101) (lf 7822122127965194256400) (lf 1044953874765250648) (lf 48932092846101)) (node (lf 2056363) (lf 123156845821996) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 140754334023716) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 130851414065166) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3441021) (lf 135251071254566) (lf 1105927)) (node (lf 15503646887) (lf 783709903281045528) (lf 15503646887) (lf 15503646887)) (node (lf 56630151028807) (lf 1008911876090331200) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 1107994370387132486) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 10469531676) (lf 891802890870849572) (lf 25840603766799)) (node (lf 1071961176664227982) (lf 7822230220953321111580) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 85222217662476) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 101164197019656) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 13422362659) (lf 1062963873617641528) (lf 99516071190661)) (node (lf 135802102669463) (lf 1008893184392658974) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622395033) (lf 1130534358420930582) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293449) (lf 1098956382188716044) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 774698305979777040) (lf 1153051262549065832) (lf 7969822186296669536392)) (node (lf 16980123837) (lf 9297978763947629002798) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942032) (lf 1098969578946330662) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 8707836058382994440206) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 118759604551736) (lf 11208351879)) (node (lf 127555698213028) (lf 9297978751853001097240) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166948361) (lf 123158724870216) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 1044953871208480856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6420178585566483398790) (lf 783720896249823267) (lf 936856485773213734) (lf 6420178585566483398790)) (node (lf 92487031301390908245950482) (lf 85767142080540) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311307530389) (lf 129752774836236) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041811574325428) (lf 747672308155727880) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 30238650327059) (lf 1597518) (lf 1071971073677705284) (lf 30238650327059)) (node (lf 35737953542169) (lf 8264925065921484406828) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 13288824902) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 882795691481792524) (lf 3408153) (lf 3408153))) (node (node (lf 120956816408724) (lf 98965710602256) (lf 120956816408724) (lf 120956816408724)) (node (lf 516143) (lf 11677581358) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 129752774836272) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 17181081620) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 747680004737122326) (lf 1138823)) (node (lf 1400995) (lf 7379400274593406222360) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 1008905279020580916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1130512371275055172) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778631) (lf 864774695835664408) (lf 135253218738246) (lf 10268778631)) (node (lf 59926672416805) (lf 6420178592157042720796) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 1130484879457419272) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449731119) (lf 1130538762373087342) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 95668451000366) (lf 1071964470836232240) (lf 3422724115)) (node (lf 134702591025331) (lf 6641611579735509680158) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577667271) (lf 1130534357884059662) (lf 16577667271) (lf 16577667271)) (node (lf 9445872513899808129212) (lf 8781532959386884407304) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282224791) (lf 684626313432203280) (lf 1107999870830952518) (lf 12282224791)) (node (lf 1548467) (lf 109962706092076) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 137999715532836) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 1062968266563715084) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 108862657576996) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 6420241640352802766872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 954863182198456374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 114362498113606) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 135255500439656) (lf 13624270987)) (node (lf 61026184060943) (lf 94568469331996) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339945998) (lf 1130531058946473992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 202317522370664) (lf 6124985639985762959368) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 29139004465157) (lf 12214255651) (lf 1071984262045827120) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287234073) (lf 10403102742) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 8707836055084459556872) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028832560971784) (lf 6420178585559972954128) (lf 1108004269548552280) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 7084360467899201519662) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818524) (lf 1130511269750145062) (lf 193520556818524) (lf 193520556818524)) (node (lf 3326259) (lf 1153011674090078222) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 13288128560) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 9297942723055982067736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 1008911876090347584) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 138003206504536) (lf 1908841) (lf 1908841))) (node (node (lf 43432789794827) (lf 878296495940796446) (lf 8781532974780047196196) (lf 43432789794827)) (node (lf 3288719405) (lf 819740899323330588) (lf 3288719405) (lf 3288719405)) (node (lf 48933972369477) (lf 137999715434508) (lf 48933972369477) (lf 48933972369477)) (node (lf 64329148440629) (lf 118756383326216) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117108525670533) (lf 13086867532) (lf 8707836081472738623544) (lf 117108525670533)) (node (lf 135802505322647) (lf 1008893184392675358) (lf 135802505322647) (lf 135802505322647)) (node (lf 778315) (lf 11007123492) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 11140382732) (lf 3244301) (lf 3244301))) (node (node (lf 237595) (lf 9297933711458680799248) (lf 1153055660864077932) (lf 237595)) (node (lf 12684992669) (lf 8265006131814288850990) (lf 12684992669) (lf 12684992669)) (node (lf 827459) (lf 140748629696550) (lf 827459) (lf 827459)) (node (lf 3178821) (lf 936831195797438484) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 878307490117713936) (lf 135252279214136) (lf 13356032135)) (node (lf 127555698196616) (lf 105563317338136) (lf 127555698196616) (lf 127555698196616)) (node (lf 119310502125765) (lf 14227767372) (lf 119310502125765) (lf 119310502125765)) (node (lf 8389500973) (lf 1130538760896692312) (lf 8389500973) (lf 8389500973))) (node (node (lf 783713206245908614) (lf 878300894926897196) (lf 1071971071664439334) (lf 783713206245908614)) (node (lf 12282388627) (lf 1134992876326453276) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 134150821412876) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577781943) (lf 9002758780282980319240) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632912558071889926) (lf 14228676692) (lf 8707836088069808390212) (lf 10256632912558071889926)) (node (lf 12953526455) (lf 810742496027377708) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 14496235547) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 140748494503948) (lf 3440925) (lf 3440925))) (node (node (lf 10551816850382935736334) (lf 900799095412162576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 123156980039726) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 138005084799024) (lf 1925283) (lf 1925283)) (node (lf 3162451) (lf 936856484565254164) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90119) (lf 3211609) (lf 1062963871201722388) (lf 90119)) (node (lf 855771350710796430) (lf 1134986279256686608) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437))) (node (node (lf 40133852209159) (lf 13087408144) (lf 127556503011396) (lf 40133852209159)) (node (lf 11611234443) (lf 1008889885857775640) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 14227767374) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590573) (lf 1130534363923857512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854089) (lf 107213927055404) (lf 1153051258119880742) (lf 26939175854089)) (node (lf 31339638579221) (lf 9298113862040845713436) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 10403037198) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 1044909887320358920) (lf 2072701) (lf 2072701))) (node (node (lf 87421443301511) (lf 16912769148) (lf 1153049061109858372) (lf 87421443301511)) (node (lf 12416622745) (lf 9297969755648862617644) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 15838961772) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 13959036940) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3309923) (lf 114359276011542) (lf 1335435)) (node (lf 10773348923200854310916) (lf 9297861658262689251352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 9298167918430513791028) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1044942876092203076) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 107212584894488) (lf 15973613678) (lf 10268778629)) (node (lf 130304812884133) (lf 711654508266242076) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 1130494775062216712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449731119) (lf 74770012012552) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 13087653934) (lf 1062958370958917680) (lf 12013707411)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577519767) (lf 738675560972320788) (lf 16577519767) (lf 16577519767)) (node (lf 141304224555201) (lf 8707754990291166740488) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31337759301653) (lf 6346382602065745772560) (lf 8707908146763358076998) (lf 31337759301653)) (node (lf 1564843) (lf 1135001672419475500) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 972867689868099620) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 91268994875406) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3342711) (lf 17181212708) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8264916047727113371672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853765) (lf 116560447045686) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 1130531063107223622) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 107212853313564) (lf 17181802604) (lf 42333143965709)) (node (lf 91277957943850287122137102) (lf 783712102170083356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15034097808) (lf 1098963530357309448) (lf 15034097808) (lf 15034097808)) (node (lf 7986896979) (lf 82472499068936) (lf 7986896979) (lf 7986896979))) (node (node (lf 99516071190675) (lf 105564055650368) (lf 936856486981173304) (lf 99516071190675)) (node (lf 65424767508503) (lf 105563719991326) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368537) (lf 1130511268676403222) (lf 14564368537) (lf 14564368537)) (node (lf 3482023) (lf 1153049057083326472) (lf 3482023) (lf 3482023))) (node (node (lf 101715094446217) (lf 86871082516496) (lf 1071986467645800556) (lf 101715094446217)) (node (lf 8389107765) (lf 9297969756748374245422) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490641) (lf 972868789379727398) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424567) (lf 936849887092736014) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 15972810800) (lf 4764917767)) (node (lf 15637880999) (lf 8264952076524132401176) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964805) (lf 9298167925027583557696) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 138004682899566) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 107212987531294) (lf 828753594659766310) (lf 87420906365067)) (node (lf 4362477613) (lf 864776895597117468) (lf 4362477613) (lf 4362477613)) (node (lf 64327403610133) (lf 107762541953036) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461493) (lf 135249057988616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230220957885309074) (lf 1597516) (lf 8560181070686570725444) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 9298167906335885885470) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 2056240) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 1703948) (lf 3195157) (lf 3195157))) (node (node (lf 1269899) (lf 783705505100316688) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 95662746730542) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 108862053597232) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 108861583835156) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 108861718052886) (lf 286739)) (node (lf 8191210140077751713934) (lf 123154966773776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 105565196386356) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 1130531062167699512) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205138888510980100) (lf 774702701744513048) (lf 135253084520516) (lf 9740205138888510980100)) (node (lf 15771984011) (lf 10201186328) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 16912449614) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554371817644) (lf 140754334580840) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9731948680) (lf 11544059948) (lf 1107986671322202160) (lf 9731948680)) (node (lf 64325255864341) (lf 6420241643651337650206) (lf 64325255864341) (lf 64325255864341)) (node (lf 9002984002601856041108) (lf 882790748645785614) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719085) (lf 140746615554056) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893319) (lf 5829855753602429288464) (lf 1153052359644790852) (lf 10268893319)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 16846323828) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 1062950674377408524) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 936856484699471894) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 6715326495137909162008) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 7822284278442500816950) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1130534361507938372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187435657) (lf 10201096216) (lf 127557845188696) (lf 110511187435657)) (node (lf 129754989961386) (lf 6420241642551826022428) (lf 129754989961386) (lf 129754989961386)) (node (lf 59928551661581) (lf 882790748243132424) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935598) (lf 78074452492296) (lf 16040935598) (lf 16040935598))) (node (node (lf 7748434236364146507923) (lf 954862087988478004) (lf 129756331606064) (lf 7748434236364146507923)) (node (lf 134702859460757) (lf 7379508364282998194206) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108004269683425430) (lf 882790749048438804) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 141304157438144) (lf 972891877848842248) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48932092846103) (lf 7084252365015470014480) (lf 9003074066341757288518) (lf 48932092846103)) (node (lf 1466523) (lf 1135001672419491884) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 1130533259848810532) (lf 1843423) (lf 1843423)) (node (lf 3359023) (lf 13959806990) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13960003622) (lf 13221666949)) (node (lf 11745419399) (lf 6715398552731947221016) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 1130534361642156102) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 954852741669879836) (lf 17181868148) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 95667980976156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470512450370236071954) (lf 140754333794312) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 16443662515) (lf 90169080578056) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657349) (lf 13087801408) (lf 8707755016679445807160) (lf 86321931657349)) (node (lf 101717107957911) (lf 109961766567966) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493385) (lf 138002669158422) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 9003083039456151584776) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 7084324422609508073488) (lf 8781713147352444665944) (lf 828746454143238280)) (node (lf 12953559221) (lf 7822239238048180518958) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 1062940781927301158) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522875) (lf 972891878251495438) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 774708755769425936) (lf 107764488110136) (lf 11208302727)) (node (lf 15637717129) (lf 819738700300075032) (lf 15637717129) (lf 15637717129)) (node (lf 48933166964745) (lf 13422411848) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 138005219770486) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 10940039198) (lf 936849888703348774) (lf 96217938927759)) (node (lf 1466419) (lf 9298023790048298139676) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 118757658394636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980596) (lf 8707601867903835865096) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 116561319460942) (lf 972891881875374148) (lf 1237015)) (node (lf 35737953558581) (lf 7084333445201925619756) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 13154607172) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 16375513100) (lf 3211543) (lf 3211543))) (node (node (lf 10478164998020038606860) (lf 810727102864588816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 1135002771931103278) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 138003205521456) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 130851816718356) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 134150485868566) (lf 1204357)) (node (lf 417827) (lf 6420169582758764707864) (lf 417827) (lf 417827)) (node (lf 141300197728441) (lf 1008905279020564532) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 1130538758749208632) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 878297595049787416) (lf 127556637229126) (lf 84122371432583)) (node (lf 24741897609229) (lf 9298167903037351002136) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 85221278056456) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 1099009161364930670) (lf 7449927727) (lf 7449927727))) (node (node (lf 114358941237384) (lf 864786796906020910) (lf 972885277557686320) (lf 114358941237384)) (node (lf 93091568025198314593337364) (lf 774706002561171486) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352151) (lf 1044920335231418382) (lf 14564352151) (lf 14564352151)) (node (lf 9445872513900345131228) (lf 7969876220142187741192) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282159251) (lf 6715299469142098378768) (lf 1062963874557165638) (lf 12282159251)) (node (lf 516123) (lf 7822284272944942678060) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 2097307) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 118761215164428) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 11006246948) (lf 2483101701)) (node (lf 15369281669) (lf 8264852997332330070040) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 774708756574732316) (lf 17181638744) (lf 1006739467)) (node (lf 61026184060971) (lf 774704902915325980) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197523471) (lf 114359612276744) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976881) (lf 9002650693891923230728) (lf 7449976881) (lf 7449976881))) (node (node (lf 29139004497941) (lf 13087703092) (lf 1044953867785797680) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 98966650126366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287332425) (lf 1044920335634071572) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 1098992667415445512) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846089) (lf 85771570872336) (lf 1062968273274765400) (lf 48932092846089)) (node (lf 2056347) (lf 9298167914032467279916) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 91269867372582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211569) (lf 135249460641806) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3473789) (lf 17181229094) (lf 1006706695)) (node (lf 15503515783) (lf 7822203197156533583896) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 12885524544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 13087506460) (lf 1098968476816900132) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 98966515908636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990867) (lf 1269772) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 107761266884616) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 13423370312) (lf 1071971072872398904) (lf 117108257235077)) (node (lf 135801968418983) (lf 10603823134) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008925627771322520) (lf 1098963531296833558) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3326217) (lf 140747017928716) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667656) (lf 7822194185559232315408) (lf 1153052362060709992) (lf 972878684850667656)) (node (lf 12685058221) (lf 864786791067549742) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909264) (lf 1130537658029604902) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506497) (lf 8781695092272004923406) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 127555697705016) (lf 13355835527)) (node (lf 127554490237064) (lf 864774696439644184) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1130533263338471512) (lf 1941613) (lf 1941613))) (node (node (lf 711647915559436422) (lf 783720904101576748) (lf 936857585284857894) (lf 711647915559436422)) (node (lf 12282405043) (lf 954848888547278876) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 138004547862540) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327047) (lf 138551552344142) (lf 1098992671441977412) (lf 30238650327047)) (node (lf 106115288719541) (lf 95669054717996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 16845946950) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 891802890870751244) (lf 3424537) (lf 3424537))) (node (node (lf 990895282651873428) (lf 100065222246416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516127) (lf 1135002771931119662) (lf 516127) (lf 516127)) (node (lf 1892515) (lf 138004547862576) (lf 1892515) (lf 1892515)) (node (lf 3359055) (lf 8707601874500905631764) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7305658333195195957270) (lf 1204359)) (node (lf 1466531) (lf 702645109854011416) (lf 1466531) (lf 1466531)) (node (lf 140750441922748) (lf 12080234548) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 114362363895876) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004103) (lf 89620398833688) (lf 17181491270) (lf 13490004103)) (node (lf 59926672416781) (lf 6715326497336932417564) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 10402988040) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960527) (lf 140753461534830) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570207763) (lf 107214061289518) (lf 140750642249776) (lf 5570207763)) (node (lf 99517816152213) (lf 7084333437505344225310) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564253847) (lf 1098963530759962638) (lf 14564253847) (lf 14564253847)) (node (lf 9335178535360133824700) (lf 1153029265873731592) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159239) (lf 7822104113566684741648) (lf 8560262136579375169606) (lf 12282159239)) (node (lf 1548459) (lf 94563235102764) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 828752501791981604) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 140751984590860) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 13959987236) (lf 4630618117)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 1008906378532208694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 138002669551686) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 878300893853155356) (lf 17181769832) (lf 13624500363)) (node (lf 25841409253391) (lf 9297933718055750565916) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085524113) (lf 1062934733338279944) (lf 123709085524113) (lf 123709085524113)) (node (lf 202317522370608) (lf 7305577260705321746440) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 46732801187861) (lf 12215148598) (lf 140753058463792) (lf 46732801187861)) (node (lf 1499191) (lf 100066161770526) (lf 1499191) (lf 1499191)) (node (lf 1549291054346960920) (lf 738675561106538518) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3260675) (lf 8781623031379431981064) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 6641539514444890226704) (lf 1062977069367787624) (lf 84122774184073)) (node (lf 4362575901) (lf 810743595539005486) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818520) (lf 891803996086911014) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391797) (lf 882783596853985294) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1703984) (lf 1543626759)) (node (lf 12416508069) (lf 6715425574329711493144) (lf 12416508069) (lf 12416508069)) (node (lf 13490512007) (lf 12885540928) (lf 13490512007) (lf 13490512007)) (node (lf 1621353597059760200) (lf 127557308735592) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 25840603750407) (lf 878297595452440606) (lf 8707755005684329529380) (lf 25840603750407)) (node (lf 35737416622097) (lf 8264961085922410414108) (lf 35737416622097) (lf 35737416622097)) (node (lf 46734814781461) (lf 91269867290636) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329300533) (lf 127552476479496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136348821) (lf 116553870311491) (lf 1153051259327840312) (lf 117110136348821)) (node (lf 135801968320663) (lf 10603839518) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765570287955020955674) (lf 16845668388) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162383) (lf 393228) (lf 3162383) (lf 3162383))) (node (node (lf 253979) (lf 6641611572038928285712) (lf 1153055660998295662) (lf 253979)) (node (lf 16980091053) (lf 105564793733166) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 140754334040102) (lf 942183) (lf 942183)) (node (lf 3195205) (lf 8707538824106122330132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 107212048007184) (lf 17181376568) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9298023787849274884120) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1135023662652096588) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 140754334449752) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206178758790) (lf 864785697394393132) (lf 1098992669428711462) (lf 783713206178758790)) (node (lf 16308953267) (lf 954848888547295260) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 135250333057036) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259766) (lf 882780298319101960) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10256632915856673923078) (lf 1135023667417153620) (lf 8781623064364780814404) (lf 10256632915856673923078)) (node (lf 106115288719513) (lf 810742496161595436) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 14496784472) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 1098969576328445964) (lf 3473693) (lf 3473693))) (node (node (lf 10551960982613777399830) (lf 900799095546380304) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 9298167915131978907694) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 138005219033136) (lf 1990851) (lf 1990851)) (node (lf 3293523) (lf 8781532965983954173972) (lf 3293523) (lf 3293523)))))))
set_option maxRecDepth 524288 in
private def p31070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2e1748bb4a61344bc89886b522594c1e10d93058cae0972981c3fb2501176634c8b5e8baf17642b085d68f9f21a41cc87db0f9d1f1e42487c6a6030d5429541f983c207e297fc5b10ba14bf618d8162a5f70874143802ea5af017496b52f9a3f20e240b152f7868a092297ac3fb08314bce3228456a5e3194c3564457884e115a977c42700d21162976c05b00d23caa975c797107f20cc41f52e985ee0ee2973c3a107660aa2972c21b0ca6180a971c24925c31e743a752df84d60aa296ec08f0f271e4c96dc84d0ea11ee642287b8a5b31e7441552d7884e115c04787e58fca212c3a752d5803e009407b52d3850a0b3224ac42d092a012c22746d18c061c0c368857ca5a3124c332422b8422499c115485187ce102a3a2c8510e8a205c2dd443f884a10fa967c84b0fc94b361088226a59701b405a52c9859a1ab2963c24f0d594b163238664a5831c0c96052c38eba1e52960c6cd0af94afe185860d008208a295ec60b08e6197a95dc285017603d295ccf67020a3eba95bc6e90e354ad60928164a433100490c47778eee16ea959c1df07de05cc0ff52b183be0fcc0708200a55b0f9c956527f87961a0c385500b8b7a1dde2078767903a207c3eb420b83c6082a211c58f0cf648220b6c1dd0b76139c0f6416782ce005c0b6442188460e6c210473b809e112a39cc0110e761ce2282c5bd087b1c940a0d1fd102903f64248776810b187c224400b80ba0424005905c801b1834113400b82120164805800b0212040402d805700aa3ea4824906705960032005c1090016417a006d279033a03f2005c1090106021402d805d00aa412432c92750a3e4a64831906108f618cc82d800b001a050481b84db09c63f848348125009a0cc40b4843d032249fa27bc4f70a0a15f2006c00d00021d9a17fc2ff07714abe17b8362a55b0f042075261a3d22bec0648abc8a4b11ec94c443d8cb2086c21781090106021402b80551ace3ea46b282cb24ea4a64833906309021494293852320c241ac93084af0282002c8328fe1206e04940268627005e10f405e84db09c615f4834871506621bd2955c42d04320144017454189b61502954c62508914a9e23f926aa54b189422852a3a53e197a950c2850551347668e8d1b0af94a7e94d882ca53b18b4028844c8fc3204c3f0414189ca00240008140a53721343c95275890649ae32592989063049c1dc479b809a0cc40b4400b8c66182c005800124ea197c0648831044e1d0e3a1879a8ed71d0c3b540c183ce030221ec00d0002182c319843c8ecf182c21ec65f24be11020a0c541087a201c42680c70ece0502404c83310111e169358784a53310bc23152978ca24a5632c82cea51f10bc947478f845e00ba3a5c78f0b7a1d2c4105289a5121e12949c69505a521963a3878a8ff321943fc52918cd61aa2930c63524c14a3e32c8462a51b086c12e528b824a06828f7c59923dd4a2642f8814a50f05740a6802ea50b05240ab802ea50717e43775281850a0b4a93fd05d24f241220fbc59d03ed49f693685bca4f70e2492052798436196412e527787a6107a3aec8450eb949d63199260a4d3078493447ab8f561fde42f87f68ed320cc3b452738d961bb238ec7010e3949c642687dea4df1cdc40b47478e8e1fe2936d207102d49ae42f884ea4b7078492d526987a607e2933c7e110261e62932c3d1246d10f60068001087a15043ef884d100d496e2cf925aa4c70a149195261801a0004305843f0cbe497e3ef884d105949760f181e701ed496e1f081f8a4b319ac3454835906a1afa42ac7c11092215292bd0b90d6e42ea92ac285059d494e3248664a4a3187437785f30cc9493e2f386fea49b17cc2fc86a8a497179c2f486a8a4931d2442c52478cee48da42ec64f0dfd20d642e885f106920e63a38838a45f0f249175245a3fa213a921c5a90d321c82920c3d1083148fe1c48418a47b0e148fb523b86d60eb416b5239843a087c1dc5237850a0aba8fac69923e948d61cf82ce8f53489c206477b8faa1cde429877a85071cdc3d48282a46708b41eb82a88f7f214c3df522b886210cc2be4837863248aa360c8370d8148c6175840ea45f164c33e870aa45b0bdc915c28507ae0ee2914c1dd0b2607b2913d2070fa948961ec81510825488e4ff80e1138548860fc81f507b205a290fc38103ad48762c98708a43705640ec521983c6062410552178c3a199290ac629089d47c63c8879d90961e72358d1f108211abe35785f10d61484e06b920081f703ec00e80fc8fb31d2c3ec47b58e961ed2411c737104617923d8c7b10e49219641d88648f63219441d87b0a42330dc1b78c12a41f0b1441a87af90be1eba906c1e30419482e268850ca4131afc3858837906e481e4298850a40b1f4c901c85f0f0948062d581df0d320fdc392820123ff219c3c6c81f0f1947f642f885ca3f710641ce83628e9b2174432874d0e8e213c3fc870b0ab612f28fcc38323ef0f3c20c51f587d616a439291f3881e47c642e885f0fa547be1ee81f8a3db168c2d38b5e8e931d243c0476382161dec4298762a3d73e647c386b71f3547a68f48ba5018e276a8f4c0c5019e28128f3c5a30b7907de0f0815303ed104e0f081f68823104c1c68410a3cb07742c383bf03d9478e0ef85a707d207fa2e0c0b303b116fe2e085590b7d47861b983e50821) (ReplayFast.packedGroup 6 0x1d8617c812e8e7b1d8439e53b385ce47d29d8c5b104114ebe2839214a75b012c9c5c61f08994e066d18da50af948ee1ff923aa6fb01849c5533f8c72091a99ed35126b54bce30d866485270a4c183839890bf217c979533b8c4a1132991d24b25894bf64309207245d4b462d8920ca56f191c94852218b3207d242fc7ed0f4e091a429c7690021213606d873882db161c0b6475588e21d52425c1e124412126034937c90770f2c991482988da4e1a413c057271520961a28824903f016c9ab481d885a4cfa409c069267520460349380901f049c97e400d84220032406c701256d202e30f92d083db07740f641fd83be07f2100c1df040108961088224844708441114229842208a20f7c1dd03dd07c60ee81f083d707740f54443884a110a101c1df040507fe0ef81fe8497084c12542438426090a123c213048d0916109824488b7109c22d47db88e64cf23c1c7db0f051ff640f87fc8feb207c40e47d1903e1fd239fc7d10e7d1d5e3e887568f77204c3dd474190261d023f5c8130fd51fce41d87f28ecb20ec3b247c190921f023e5c8530f950e6642983988fe3214c3f847ff90be1ffa3e1c85f0f850bd642682f48eb721343ad47bd90961ef239ac84b0e69179641485e49003209c2f2455f901e157a3ffc80b0abd1ff6408855e8f9720342af44cf9002133a3dec7fd099d1eee3ff84ce87331f2c1cc42f58f760bd239fc7bd05e9004639f80108e7b1cf400847358e6a00423a0c74100214d26387862326914de60f0937888af018c22b53378a864cda9adc06926b54db6237936c867b10bc19e425d8436097298dc2192635089e3098226a5e701a497952b18b564ac239dc42d0e7549061fd9240a55310b495452a5885a4a92042c42d010947be0f091ee825f079409744ad886212b20f9c1e103e507d60f081f4847b086411e444b885a112a228c42d08a119d638286748e371c0438d47198e021c6238bc7010e2d0c0e10f83028413078c104420f83c6083a103c1e3040d1c7e380871ea43b0f3490e444d885a1132224c42d089149e603e9278a53b10b494e53ab875a0e9c1b1539f89a214a296cc181005d0ace239939e849318e410992d904910ab6156839f05654ea632a9298a67b010c99e53a780e24e963289298a45b19ac34447cd87fe48b23c0c7810732207c3e653a3860a05a23d3c7d10f4d4e8616f8a5aa73f010c95e925f26794b6696c865ea73b005407c480590a6201299ec4250c164cf29cdc77b081111662138458a73304a42be539784260b041234441884a11029cac6090cbd4e4e1098248a7230f6c1dc538f8206023a982c07904360d7c98253618c464d829c6c035036602429a5c21326954e2e31c9356a713042404753878c124c729c2c66d0af94e0e335936b8e1e1a229acc7df0121211e3258465253113d627a857c8f4701943d148438c96118e217807108c5209602d864326d514162d285048ee714dc549400f8c7619a437c8843108e21343e888250ee61794007817c8ebf212c3af48338c3e14049ac47c990be1f241cc47718ee220cc3a953678c964d9a9abc21326ad115e31e84b708ad4df6213864526fa4e061a1935aa6ff072402380b4891710bc325848b08c54dae04a86c30a271be49b587a68a1f143c2b18512a6eb01a49ba444f885a113a9bed35108b14dee07287e98ec21fa29bcc59d03e94dde1cf82cc8edb212c3b6431b864a0c6c1dc5375a6aa4d4404ac21301294dce1958166a6e317d42fb802e869f0d3c1dc533b884e0d2c99d935b26a34d443f553678c3e4d9a9b7c19103ad4db602e935486af0d5c1ad83b8a6d71f4442353698df220f4420c84b10814bde109805b012b190c97b40938cd61a32000c093000202529b3c47f0cc94d96212803908814d8e32386aca6b310b49ac5347a68e1a229b0c6cb0e1e1bb296dc7370f0d1f7e96d87dea6bf00e49a2535d8426190c1a58248a6b3013c9ac535b8426191412453598926113a971c21303560d0c9718092a6af0ae41235355884e4cea9a9c82f0cbd4d4640987a4a69f181c32f451b8a36145c2be534da59e20aa9a5c2bb048d4d2634593478bf21bb29a2c4250c2a138c22045318d322822297c52f0ad614c29a1c07d251d4d06268852ca67f1b2c3148602a67b139422044958c5213fc24a5215885a4852422c34b10893de601b80331ef14cee32084588eab4c7402e882f01220da6409875486cf0d9c1d28368a57f084495f484584264cea3b0c8450ec1005e00b801303414cee31c806504911e8e109811b034e0d0c124817d0f464ce64198770867b01dc2314339867a0e7419c53378b2a4cd62d785d0a667062c2d9852ca663123c30f8664a65f0f041dd83bd170d4cb69968fe3036641d2996c1b1036e3faa995d0cf208e0c447fa532987d2169c3bb5327a64e3fac83a81a720254c9e9938fe3035e3f6a993c1b50352403237ac12502c51bc62ca854f0ba11a4e37a85eb0de11a3e34985e90d1d4c962e9849b0ba94c8e2c780c924fe1a0c152932190ae1eb641d87aca63f1cac2eb531d8c6e197a98dc62d04794c6633586aaa62f1b2c3774a2f8d9618a4377420d87420e6c2d8820c84bb1004201825c945b28c4516836f145d4c561ff8360a627179c2f486aa8f631ec4162531181922be2113c211007a0a84113530f8e021cb2986d24d0de5)) (q (ReplayFast.packedGroup 6 0x54de0f381e30002510c08080f719a120362cd83db101954d606781eeaa6709341c0827aaa6305641c381d4aa5f14dc500552d8c4a188c284552b8e0a19c42be55298b3a02f42be83a303f1549e2c39478833706540cd802eaa4b16940ee85870f95548e26885450a15548619894ecaa3f0a2c169551d8b0612d2a8dc6e50dce180a3d8c28101b21ec2a8cc4010b66067410555178be6179c37955158b66062c10455138b66062c10547b185b60fd435387b0aa2310040cc8206aa1f49bc2dd550d8b46542e2c395012a1349bc2de55078402541694485baaa07151ca795501879203140f75195a2e23cc42359194a9ff093416854fd8cda12b2a7dc3e10e35530e2cf94c2a9d7167ca7554f9873e0e6ca50c24f294153de0568118a9db18ac11e42d58b3e53b2168c2d5074e0b420a9c15326f153561ec94d4a9eb09341b351458d264512101c0d3040553ce0a9850aa9e34eac16744dd89ba1ffaa5ec2e70cfe52f2a77c599244953b60a894eb87c2104aa74c5af0a961742a68c59729a1539e1fd82cea9cb0514a71c4d9025d53861fd923ea9bf0f4c9ea54dd86da1062a6dc3d50e4e107aa6cc69b29af0fdc2d68724822302b4088474d8d321d34a4f54d582a207ca3dac0e1058b0b143da84bca91f04c4a4754d387f648f2386c3c903e21b843c1885b0e192136311884d0d195346393871ca99f163c38554cd86a201e494554cb85ba522220ec3cf08394a4e06992928f671ecc16247c587321f141a647b38f1a1ecaa31c59528c5532609881f2a98f093416754c585020b74152470d8d06163c38654c387c21c7293fc58f24fd53061f081f6a97f1b8442a44b5895212d2a5ec3eb29771a642d4883484b3096498a54b987d61c8aa4fc5a9293d4f561fc93d4a96f0f1c3708708a96b16ac1fb949ea967193433254b18d361c92a57c22d04e552b6312844ea957094c1b054a9a44e1c2aa53c7d10961529625484b090ab0f1c42a8708a94718a422654a181da0b32a4fc6990e4952761c4809d03ad526e1e685930cee1c2aa4cc22d292a525e38782aaa92b08b419a549387a251b2a48c4d10a55523e36b8336a91b16bc2a585d2a91712a425e54898d3620d2a43c4c50bad20d641a8724a6430ae41a6486590ca12f290cc5b124310a8e33e922f26420a8aa42c3d528d9519e2019466a9070fdc3919481a3fe0802a3fc5a9095251d2a3ec6a70e4951ee1c49240a8f304dc0f654778be2199242ac855062d51d639287f9097902fe15780bf0ce612b2a39c13103d951c620c83a7055551be0af84128ffb1ff4433546d87f6107a279c4f30af94ed62cc93b4a8d715ac284546985e21f22a31c5af28c512cea2f84b283e30f0c2c480cf027e07c2a33c0ef25a151961c48420a8c7150c2e9546181de0b4a3dac7b50ff5517e3f9877ea8bb195423147d18fa22162a2dc4ad0af9516642b87f309691dd639b8774a8af0df420c54558552514e1448688a8a31434284944f809e4ceaa19c04d2865513631186ef289717e434451f787f20ddc8fb544986fa10821b2c16f0dee0d9280fc24d05993bde2cc92689d9716640fc478b82161d943c54ec9a03e3b2c03480671d913b2e80f8ef700ca3b2a80fc05900b6017480f544780b611bc32294410121511630c93f6931f26744c980e1131d462e30e861f2315510e02b8107011551063a7943fa59e1162a1ec645048d4e4637986ed05ee4e42a1dd3f702124b72a1cc2e114b550de03a93daa86b140c3cd54338252058aa18c03702124b74a0e542fa7b60b2c0ce80fea85b06dc005c09100160002a15c07727494ee601c81b726b34d649a253b789d24ee23a3c33f276d157e3a3855ea85318e432f54278c724af2426c5f90de51db61e9841882f31d3c3b6879d0ea2084c9f9834302361784121884d02f10c2e1858222a82b18b4a0a54258f2608a29d1c6192745508e2d9920ca8431194332541f8d9e0c0aa0ec60d27ed506e316805108a150661fc923ca82f0e643ea840ca71f00cc02b938ea82b014422745198a3214542be47698ed208a29a9c36926a5504e280873aa75f013c9d754118c2e4fda9fdc61f27f54d2e31f934aa81f01f4953540d8c7e207aa04c30d2811502e03d926aa7fb192c9fe54038c7e00cc0819402a813185c114540785ee0d92a02c64b06791da63b48142a8070b04a00c08f27ff4b8412353fd89060cf29fdc47f08991f960198103011b015c22b87e501194fe639a875901a14b2e0e292caa7ef00f414d92cca7eb010c1858228a7e701941a19392a7cf011423493e704514fc617b83ff06c94fbe2b0852ca7db056490553eb830a04ba9f4c3fb23f14f9e94d882d26394f962b585d0a7c701a4322934aa7c3139422053df8c324b349338440a7bb05c439a52bf87a210641d382aea5474afc30692a2891701c424547698ed21e5a9d1c045088208a426d93a2a71b016c9c653db85964f66329928c89eb13f427a41798236069c0bc53d780ce11629eac37f08314f4e1fc841aa7a316ec3e58816a6f7018c22b82bd26f54f3e17b8332a79b141c22853cb857a27a29e4c5f10d114f1e1fe841ea78b14240b447178b2e1c5a9e1c73723c94f061cf81f8a77f0cac28453bd8b2a142a9ddc60b0cbd2076335881ca773185422053b7a7261cf69a8845886d70e6c1b540e58e7a03929dac3d30825) (ReplayFast.packedGroup 6 0x1a3431a866b1c990ace6b282b3000d18d667f86510caa3a6a21ac05d08b10ace159875106d249c4417863525790ace15980391bba182c21a9271105a1ae495e9353263a18c431c8d2919fe33a47268e551b7e4e3c1a994371a2133fe29a85710aee079c6988dd90a5a3a6c67f942f271e3482698c527252233e49b88d529a534a4470944358072182c21a87db08824d1426d8d6927060424005808f034634c402d81e11baa4dcc6944d31a7060424047805d001606b40d181e503ce086c12f8d571a62014c7514d5783c2078c6ab538383c2334c67e832b02ce068c0e0809100b233526abd4cd02ce0cac6ab42b39bba325c65682b30c72329412f8ca3283a1e643f08634856700fc30581e503c2197c159882d193649c494d8441268a511426d8cc719460cac026816a9bbb182c0f281e11bba197c159882d105e49c494d83691d3e325c64d803f288a11049a28ca309b6331c026833102d53776318863327061d449488ddca70749c431a4ea3885e00ba74fc039036e002ca9b4ddd998633e401c942c8c6b18e431a86330c62182c32e95391bba4a446614ddd80724d7c22084db1bba4a4474b4ddd8c46377474d93831d45377631186cb26c23a7c6ee953d8cd64b92a9cc5352a72255aa9dc4e511a154e6216842f09494efe0f281e10ad215dc0b293bf02c54dc60d6800aa6a718d432f4e918e1e0ecc1d093490d263a0611c82a89cd31894246844c9c5301746fac1b70121373e0f281e726e134fe30d84990cc9349e3c9808a800f35940038d8692a312049d2490380b2069404548f9816e0414068400787420ecc15788f91206001c64f8951009635bc14f8e2899eb35d42348d8292a3325c0258049008e37d435d8cf312a233d4aa08ba499eb191c24e921692a3334c66d8ce7074215a41d7857719fa0cec2888cf4800f335c003875b8d76360a003c109053e240c47c803107420ecc15781e1075e1d6c11082110c264fdc3c8879906d2349c4a88007084e0174a1d808b08d6387c734804f067634cc1888ab116fa030c0998734800f349c30993f70f320da43c882110c8e042414f808100620e841d982af000e119469f808b1d02044ca158dce9d0300c40f089d3134e21c4aa080c3009e1cd40998d329a7f015c69f40078c264fdc3cc83690f2a1d74084829f28764e3c00380d12a82344c71e847f285525463ad861327ee1e641b4890311f200c40f381e324ea3a04a1d938f00ba016c68889511b7d3a06693864708ca373c235846f1d024cc47114e818c8e202c71c8e358b9e13026e7c3a1053e0ecc1578dcf1016386c714c4af1749373e7288221074215a41d785771c8211d470d804f067634c4286831109ce2e02693cd27053e0e841d982af174936b671e846f1cb5349e30980311a4e013c6d68465091e11fca1d805d1c7936b630993f70f320da404284ff1a7234cc72d81b30016510c2378d3f9a2650ac71e4d398c8e4cc2693c4af0c3a184c32395410cca1194241943b00ba386a3adc9030c8e042414f88f900620e841d982af03ca15a42bb81e70eb6349c955804d0c4208cc1368d39174a12bcaa08e051b7634bc0d8805b01161d3c3ce80951c6a1b2c37986650932142a69cc569074207842bb871f0a2234fc5be8ab7174e2e84370813f1a7134fe2578e051c6234bc187867b170d349e14f83a107660abc5d28647095e3684998903e8eb7240c131875b1a33079c0f18951859603fa3adcd1902120a7c47c80311a1240fc05b89510ea21d6c06884af1b42123c693495180ae00c404789512885349e040810f0989346613182671b3d33d6274831117011ede94d87b692a306c40db81ab1a4e369c69f804f0a3e36842358da29237016c9a5490583ce078c71449038d6e362a47cc1e503ce552c47c821912a200bc4818905053e1adc67c4905876607841d48cf51d2224141678dcf0576246c06788ba920b098c35c8e809207361c1d083b3055e079c0f288f9043200bc4a882212a960ea4a9d82cf2a7123e6aa583a107660abc0f283a903ce24146fa88f9059e086c488802e91f337d40f281e703c623e49a995391d2236b415d82bd007a373c68c821b01ea00bc0808902aa7323e40f381e301fe07940f38d1d043600bc216953ca6a723e40f381e319f20af407f8cd09beb37d4a9c8cf49beb0a6c14f8dac9a3b347415e82b91ba534762bd85710ad215dc68582bb1a39366e0f381e301fd24161d083b3055e37d46708d9b054207940f38905095e37ac6f1842d005e086c2f79353089925466708df507420ecc15781e503c2079c10c92ab005e378c21784af0c2200fc6f38907118e031443f955112a210fc05887e319521d5ca9f555188d211ac6f8826f1951553e0f381e301fe497415a810128015536970808eaa9707940f39547005e55262fa85fb0d51551e2fb85fd0d5155161df954387d21032482c1e503ce2414483802eaa8333b42578e1eaa7b078c484890711ba038468784af19a14d4e247849104ed3926086925c9c53043407a4cbf80ba18dc3059353011d240e4818e81085a38a430c803f085e39241348cbf08d654f2481c873085e39242168e2908d20034481879901620da465f953f80ba023aa9ec05d287554ee216953b053e241c2578da104c61aec713553b99b6098c35d8cf291f307940f388f911ee00baa9cc29d19b5))) (q (q (ReplayFast.packedGroup 6 0xacc6c1878f04ce211c0058e71194649ac2438569254e079c0f2842f0f1e086c01780311aca001c2bb8caf19ca339c6778e9f0ea249c49a28cfd0e1e3a44a2681610a1532be651926b090e4a9c3c7800b1aca387c7058e5b1d3e1d4494d944504c640fa656c2a90d1d3296154868c8f1f1e3c651c00b196d21de04792e126951e3e3c7800b19d91e3e43b88470f1d32660278d32992f34cc0d88e0a8f1f35940058dd910ee001c30d842f076607941d081e7192e19ac34682a904321e3a64bc0331b86016c047874f0f3a4d2c732487780160acc72f400b8566002c6c147e583ca078402683270396058a005c8711aca001c1d983a10752186c00582a90fca325c6618ca310ee32cc13182cf284218d46cd8c98994708bc6e74bc399be374c6df86351a1521de10c81e503ce10bc3c747e587420ecc00582a910e235943f282631a3a33fc1d482d3043207940f3822f005e043c43b49e3806600e467347e587420ecc00582a910e2079c1d983a903c603fc13182ce8f7335bc2358d748ccf0e841d48418875f0ebc17082dd139d076e941868a8017001c33381db0c3621c46b283b303ca07841d485690aee079c34685fb0bfa17c40178bc3001634fc284826704da0b3c0298d9b19fe34743dc83830712059a3dccd9b1aca043c1d7c9c905ce278a005c0071786079c0f2861b0d1a17ec2fe802f006217c433381db10e235941d983a90016098c02682cf0cca119424c84831b3633fc3dc87e50ea21d3c93892cf19460ebc6908e229947394474b84571a3d1f960478cad00ba38223dcc0010ea249c43dc8ce7075e33f23dcc7b9075e38b470d87e51a1d1ee67288e970fca347a1d7d3b726be34d2005c0070ad20e845e181e703ca186c34685fb0bfa00bc018866703b635940f083af0aee014c19a87b9093214240b381a308ca12646518cdb1b42369c6d9800b0fbe4d7a651cdd50932120c6518cad0ea24a6ca048e31288a33f25e1c1e703ca001c30d868d0bf617f401780310d1e199c0ed88711aca0ecc1d481e30e1e1ee4232849909062f0c6cd82cf04c6099c65180f708ca04046568ca51ab932b6047800100ba06dc7204ca59a021d4494d94451c71328e6728e091c0a367c02e8c9b8c3250ea5e1c10f0f7212642b880070d1e1c3c2b485d3098d1ee600387958c3651dc34646678c361a342f8933083b721c464b80071aca076c34742f3a58603420edccaf19860ecc1d481db04c60b3c1368263194a0aec666870f195a086465785690aee331c179804d0466326c28884e9061e2f0a179c61b03ca079c01782118bf61a320edccc30c36328c9df93830d1a199c0ed8ca30536099c6668cad19460e841d7870f198e0cd41868b8483b7328c30c829b0422109466183b303b607841d481e3194a0b3c15d863f288a2c3c55787910f2a09cc06380c30f3a208c3dc836d05da0a0c12282f307d20efca0b53bf994618c4326864b194a32cc15d8069288a47c41235383a88a186401f87990fc2508421f537ba6f611bc2358e22a6f7386c23a8e40a53f00dc0198cda9b8f0134a9048718566360c95b80068567001c1d981e50742079c1598dc710e24a7c95582a91a314a7e23293a526f611e423b8471253d4dee6598469195d21c665b83a10766079c0f282b3252a4aac1548dc708ca35940f1847908e2376472d8ced1ef240fc71e821105365074a1587910f32044c689851f06d221c44dd80b700ae35349ee9442a52b32dc23b8e1e9c27240c6994dc7856611946b28dc7252a11c465f865d1c254a5694a8d649b8f0acc6b28dc7252b1ae46614dc783ce07949558d6508ee1ae47164d5787660ea40f381e301fe4a5419e42b39aca0acc35c8d8a9a2b03fc0874cbf8d723932159c2b31af2345465f8c9f1aca371c0848033000e355c4a892910c62194c6df805b2a9e023c688874f0f3a209a6abc2b31a2a32fc0f381e5255619747208d5727494dce32886a8a53f388c4a88e1a997f001c3358c9f1aca0acc6bc8d151b8e042401981e703ca4aac313805d011e0da44178cbf263a1824718936b1c7132fe64f8d65056635e468a8dc7021200cc65f4dc783ce07949558d6519de339c01c929f1b8e33e29b8c05d251d4a7e35c8d649a2b35e46b28c9f05661ae468a8cef19b633e401b8dc792a233a431b805d1b8e4a3e0478ea38e9e3a6e96784349a3318940494d159aca1ae46bc8c9f0566345468c805d2862357268acd651a2a25446c54d159a2a369a709d28f04ed377624684ff0891371e080925d19fd346632e857b0ae215a42bb938128621ae402d805700b239346df8d111a924f6c1a8827c9a2b50c435c805b00ae39e46e38d191a2937660848cec9bab042466b4cff820e04246684635816e041425b937a856735940f281e7056618d464b8caf2556328ca0e86b92536330c41681e703ca4aac651860d263a32cc67f8cb68c6b18d46b74d57800e34c62528d298ca24a42690c535034606dc0d98e051a5e01349df46359aca001c1d981e5074207840f392ab055218d466d860d006e3484416882f25360da41149537060a068c0d681b319aa334c02786f49a43079c0f292ab19b6183435c931d19f233a46768cff88f64e9231ac6251a4233fc31a4d2183ce079495586250d72024c6d84cff8c1a507494f93528c6b00cca0e94310d721e6402e805b06d2) (ReplayFast.packedGroup 6 0x95c2bd86330066325c67046338c72001c02a800b011e1d3c3ce933f0c660aec6f3869d25ad18ce00380550c72002c047874f259e1164726457b800e01540058df119e6372c742803310ed095e003801310fa095c68d8e4484af11c412b424f8fca001c0098d87049e15ec43e8d0904ae39122bdc07f1b0e19ac003807300ea1f9402a800b0af618cc6748dbf1a9200cc047874f0f3a4cfc42282b51a163952319c00b000e01543f2807f00ea01cc6c3866b0af6335c019808f0e9e4b3c31b84588af739146798dcb1aa200cc3228813011e3a2c3a78cff1a15093e6c3866b000e01fc03980750fca093c2bd86331c8a372c6a888131a163a2a319c7e500fe093c003807300aa002c31a87a506d21fac047803319d218cc66a46358fca01fc127857b1b0e19ac003807300ea342c31a8dbf1a92211472a4635800e01fc03980751b8635344098e6c8af7001c03a8055056a15ec7228dbf0c6a4cfa2bdc00700aa002c2bd8cf31b9600cc32294008af7001c02a800b0af518d6003805500161e941b4808f0066335a2bdcced1b8600ccaa6933e849f397c2388e3c80ff1f94127807f1c8a34446f38ce91b0e095c9c7874f0f3a4df46df8d35197d095e2328477253a386a03fc00700aa002c03f84710c6e095c2bd8033011e4b5c3a792cf0c6a01e43198d028c6b001c03c8d87096e18cc69a8d528c6718dc9eb457b8c6e11c466894411b35095e31b8471000e015412b803319c2334466f873d104d095e003863708e20154005928e80ff001c02a80130016361c6f88cf31a2e00cc68d808f0e9e1e7403f8d5100f2372c322881e80ff37c468b8cf3000e1f94040816f00fe361c0098d1b0c6a3a14329866b258d093e3f2800700aa002c6c383b307524a7c43e808f0ea24a6c2bd8257049e0b322bdce451bce15ec0068da284af001c040827704ae002c02a929f1b0e1f9443e808f0e9e4b3c40e8d1908ae18cca188c969a334c646c3481d800e020413b82570016015494f8d870fca21f4047874f259e1d4494d80211be236ac6798d17288a50ec31a93551c4e185c7428e8b103a3a2243ed2e7000e004c43e8d1908e2346e6848e5e9a33391423b8e1b1a3232fa684c47108de11ac73a8e691c4d115e68484571b6118ce43e8de71a1a37c46fc8633096e4b5a3f2c007010201f43f282769a1f11ec99d49038c7e4d2c12382c11a191f961d4800700ee0ecc03e82cd00f6015400580811b0e09ec6998d8310a61f946fc8de31b6e34346f88ce108ee500a3f2c7e51206346c35c8d169207366c3a7879d10e2209ca068e8490e3372c35c8dd290a711ec94e47e588ca4a744f18d0f10e211dc4298dbb1a8a1f944138d2f0f4a0da448148719a1e278c6798d511b9621c471380b708ea34da687cd1708ee343a699c00700fa01dc03d80550026002c6f58d9f1a2611940408d871cbe4a5423c8d4d19da370ca568e5b006602dc15c85010ebe34cc3a789029a6f1d7c73a874f0fca240c69b4d9f80aa01f467ec07b00ee344c6a68ced1b86366c01980b7057233f26cdd38f19ad360e3358d698ca21aaa69fd27d0e1534d6329929097872f0c6db4d218322074a68fc013000d342e32786ac9a03125c9d64cff856a33fa3aac1b30ea91da630b83110ed133fe3ce824699fb1d7c3a74cf5857206ac1a1944325c2090a673c0c511ed336e3148ddc999b47c49664cc783ca079c10d807d005d330e30c804525ba4b323afc2130ebe1e74123824301c617840ba8734996f373c94c4cb38b5a0802657c01301fd32966f58e652696370a651c593079a1c2a482d205081921f66f884711bcd214e23b84791c4510fe8f489b68567214c0a1424988de2122005c0071aca335c08281091a0e01ac64f4007800e002c6bc8d6519ae041465140078016241405880ab1aca0ecc0f283a103ce001c017821905520acc43740079af2002c4828485000e326c05980b1093a11946b283b307420784435886d19ae35bc6c18d750c160924154843f019e21ca124c3a1075209841358d61083235a4034887d06e6092221fcd5d1ade011430c843f2889328e7248d06923310641d74905801624146bc80a3098924160f281e7120a17b42f7802e920b001c00583b303ca0e840f38ca3005e17ec482826f194924160f381e5194600bc2fd80070d1a079c0f28ca3005e10bc6e78007001635e464d8d6507660e841d482a904c232bc48c8e1b1b7632cc1678e2d120a0aec65b8d0e995f0ecc1d48caf085e39146e583b307520b3c74289050576345c65bc4b7123d246621783b3075232dc16789051a3a24642348cbe996f373c659c3b3075232be72482cd2631328e00383b3074208642fe8ca49937189402584910899326667a8d6e887f499c21f4c978d7233e2159c2b319ad15ee2bd85710ad215dc674829b270121c668b82b91b951e3e335936285670a6c6ae42118bda0842005cd6507660ea40f381e300161e3c65b8e3d1bb221c473282b3059e370c07f82bb0226344c25b89e88567002c65b878f1c7a01746518d651bb233b41598e5f03ca079c10d8caf207e0a6c1338e0b192e3264017842d1c3e11ac64d4c9980ba3264027846b1c3d325e7058d33192e0c2e693830a99330a6c047943b0ea2186494d8e1f06163262657c00b0566098c72f4ca383ca079c94f92ab13c5211e30d92c48f1f)) (q (ReplayFast.packedGroup 6 0x4c1a9aac06f27b14d1e34d8e09267f47fca6b531b833252aa949d29319294bce2738708a5270bac94952eb98ea14ec64852e78b5a4aca971c3e506e6103296ed2eb0dc54b661e08708a53f4c3c6cc4e8b9d164a7a3d9c69b0f654b1e398906ca53f0bac94f52c58e6241fa94fc3eb16120efc94f840ea58708b415652b986f63482745c1511d1653ac64a52ab9c8a21c26d9c2330665042e6d9810a8ec7031c3b1529f8faa1cdc9115295877e21c2949c3c123ea322a941c5630a55499e2d4947ca4472c244388c80a3170fa46f1501f9b7e21a274fccbf1d2f47fc0ff4365997e0d940ff4e918e6e0b943ea840e9d170bac3838e289ceb0fac73a4e89a9ae4a4c6594e85a49221da73cc70505120ee2704c5ad1c1139d6427885b1ce3325c6df4e6d830e4b62732d20503fd397e2c9870a9cb7164c1e68e5b03d938b62a681d69b9703cc71647d1a4fe1f446e54e5ba49248723d6c7ad0efd395637683369ca3052c0ad802e9c9b31241b98a949c93031c3f984b49c8b1dec2074e41a40a08026e5c58f0d06372a71ec3e707d22c9a71cc19b041538c61d6839f066938b6078802e9c531ccc8364e278cfa2e8a711c2f9005d382e1f38e0a9c3f1dec208483b85ca20ea70dc22d04ed384e95c905e9c170f945e842fb85f60ee2704c0d50401368e6d1833a9c0b0ee491c82890c0537661eb8dd89bf324149594df5850e03e26f8c20b241a01cc07c4deb898e42b26f3c4c720bd20de14283d700fe20dc1544de381ae16ac1004ddd84720ab26ecc2ab06330c641dc4dd585be4ab26e9c59d03f1372e06484b489a7134c2844dc387ca1ea26dfc7d9081936ee2a994f29b6f0fa41004db381a6483241dc3c124fe20ec42d83951b631f642074cfd87b233f26d6c67b299d36ae14589029b4f48bc2c992492a01368e1d682b09b430a14155417980ca05e26cfc3f529950a8e1e682a29b3711a442f4cf580b633d26bfc1e12a5135d602d8df49ac311bc7144d538c324f9a6a8c05b25c5353631484489a930fd4a5847538c2e1d4a6a2c4d12a051ec62d487b09a6f16b4a414d33878a51e2697c3d72929347e23c938c9a3b01149ef4d1b80864f8268cc06126ad1eee21587ba8f7b10ac3de44cf8856133a39fc2170e7d0bd610b82f4850708541414d178792337a65fc5ad197d21de1e688769a2701a4a1e4d118c36462a686c58b296d342623a935e9a0f010c9db4d038382533267fc3dd03f133f62ce946e99f30ff4968432187a607da093c321024d207e314881e99e70f54a684cf18b3e53ea677c051263533a61fb920323fa33a20a0d4b50282479a676c3fd2a2533a62d68ce5997e07fc37b816f0a5933862c185bc99bf1644a9a4cd58b2210343bd953499a74a741544cd182ba104a663c5ad109e216c90191fd0fb20804a6b82bd255932fe1fb8722996f0f342c98737240e07b4a47921c9953162c09c83cd03d932961ed81590dd20cda64cc24d262910261de82e50811325e2d6920323fa07fc1a3872290e316444384bc38b4a16ea4f4c17323c5278e6788cef0af927261ec81f6856702dc01d82b29357169c2de8505102a1a54901930301a6080248cc5bb02821c8a481c3ff203d21f60c4840106c121de2c981ee90e3031c0f7485f8c6e182c98e88479d3620aa12ec25d0415049e093941e9087016c99f4827a4e24a6c9d1481f809e4f3224bc4971085207602286190881204e311934690131c3c2e787288f73335c0818d068ea70c4411441138c4a377203fc07f0226327a2a0cd6f1afe119c6ba4113822615c42bb800700e201b429541138a82044c03884891a3e32da39ec0b5039a09d2089c07f193e044c6bc45dba4462792089c5db0226361c1d983a91936002c003806f00d60b343a9873d1ac91d4e0358d068e7b01bc64c8d61057202644f2463580d21cf22edc07f193e027c003411380fe044c24f8c9e8227361c30d94b31b0e186c962807f07660ea41678113000e15040358d1d0bb6026400583b30742272413782a88bb7002c1d083a90522026413889188a8301fc64f4257808a186496641139952379c6db881d000e379c0348df900d6343448184b70f4a1fac22d407f9b0e095c03f81130c9a119497941139b0e01fc12b8465108e361c68f82570a8201fc31a87531aca176c15d81128ea736fc2358dbb1cd2370a31ad37b0fca36b2089cd871a3e095c2a085db07660ea4167807f01021d4c31a8833000e002c02a87b9022601cc65287a506d22024019803519a520267098d4c8f73078c07d89e91a2612dc71e47539b0e347c12b854100fe1f943dc45db9c9a11ac2378e2d1cca39a473c454184ae11946c3807f08af192c97942579b0e01fc30d854108ae192c12b445788ae35d22a0c4571aca347c003800b00aa008c71e8cc719f9115e22b89e3253e506c03f8457006600d466989e3106633bc005929f04da33940db80010ea620242a044579b0e01fc95b805d0016023c3a792cf0f3a359403f881f10264dc42ed863d19f250ec1318456903f0174005808f0e9e4b3c003807508b2207631e86451ba5204e2298bc31a3a50f23f2c48f26751cf6322885e8c6b387c2358e3c8c6718649fa457b8af6265409c89aa8af704fc09d898c84af120c332424f820e023a03fc00700fe01d4127825710e236da12bc00700fe01d41278d870fca) (q (ReplayFast.packedGroup 6 0x326474f8362a7bf564ca4993df17f95666925922cab2f3194acac3d3278d564e34790c71c4f389c641867f176d389e33d8e26ab23097c15455878aa61702ac1c3df07715536175906c90fb09341c0887ca4535534914557f8382082aabec2a90cd6189c3445579a0ca419c35a9062aaeb009c01080f4a8d319dc15653e187da51a2367c6cf0ddd378e1e693e08efb1b5426c830285df55e4ac382ef0efa09645b29521184a0964ab28b6507ee31941dd840d0fa6480c6f18c8aaacb3194abf8c48a40b0fdc9025521849a0ffc99f5457849a0ffc92a501f87d6407a3bec2ef2af21df41ef872f020237aa911c4030bee17f435495208efb0964abc958705de1cc414282a9045e08643be8c252b0e100c17782592a26558cabe477d850a1df42018285049a240c17e92552a92372a8fdc3bf0f830bac8fa477d8806078c6cc83b885df0bbc3be477fa40647f4744477d96ca484c64542ef85de2c22189c6e10b1604ec42a42ef84b230941e292232af2561ca2b83d103c60fec1428701077247ec177877923fa0f44a7083132622322a189c77d0f821dfc3f99563078a30e453880c7026e0c4c1108da10cee55d28fdc3d103c60fec1428701077248e4126837d120647ec17e925501e203cc3279549252200bc1178da0a8af096461283d129c255943bc91fd28ae558cab2877d0f820f141428a95026e3124178831304420aa2a2bd4570b52322aab2c3c510e2320cac18a86a8af0fec126837d23f6559492a52ab8e52524a3d9c3f928ad05fe17187b282f70efc955400982fe00240bd558f878e36b2ac6d539249234326dfc3cd1b7d562e1ba94211a6536fe4308869061e36faac4c219043609d2ac3cbfd02021abc263958505c644c2ac2c69b0d322fca91fc3fd247d532e09b83712995560e09b9228ab030ff41e8841eaaf355e45da557f86de3092abec38b258955ee2638f66aaf32c2417480c51ebd55de36586feaaeb30e461f8591096955ce1fc837d08351ece1f987b299bf192c301420f8802083a3d6d4c50f5a337aab8c6cb2a2e1bfaab7c3f507e22f4291dc24d247555b61ff824d06fa55b43c68867197e535c37b869529e155b61be83f70b5a32cc0ff80d302de55a6ab48902aad70fbc3e19203069a07f411f80d3059955a61d68c98861f0f34187556785fa3262204c3e5081147ee12683fd23f5559634a86f70e41558e54a956186e231220edc62303b53926724885686cb480c8fe8365075a3a22163c285248e21843c38e8885870b1c1ca82c2aa9f1884156430f8e6e481c914830f24395536188921ca99734cc3bc877d0f061f243e0885b04fe532aa9cc3c50b1a04fc0f654bf8b2604fca5f553787ca1032923c3cd0b26481c9234e8987ee3a22a6ec04702c5532e189870b044219dc15553e1a7c249246d654ab8bce1bba923d2470e154c461f8949ea52704ac1814dd98c3a1bba12ccdd904b247dca9c92c698ab10cc216850884b34a4c12c859f07b607e212cc2591bb254e4a654259870652ac94983db04b2100ca6e8dd92a9d096612c954d2526496c6ec93111ebe54dc1758b99168a2bac6188c5525ce4b6c68b554d8706553212cc259252652ac1ed94e0aabf0faca4f555d80260592aadd54925c95566a7d8778aaaf0fc464b8778aaab16b41fb81feaaa70f6c374859b0e3d55461fb8c9699670fdc65952eba5d62a52726ce4d18c9553e9888f60a40b103490292e6aa9b52acaa5c3cf25e9550634790c6aa7f09bc19c553985d60ba45cc553794f60b9452355358262104aa94c69501a60b4280fd01f0e49548610e821b059d5206a6b83f70b5a5202a81c6270d15534612882d08f17035c3c594d0a9f747f4a7d869529ad53ee1f781df240647f4659834901a61f2413f82d2a9e750f416841998332064c01754d187de378a1a4c3f10b5a32fc1a481fe85f71c0c17d54cf802a02d2a66c01301f1532e9888f5ea85b50b46785311976a031498854b78d96493c37654b389b215f26d9c3d902b636ca3c4c3bd081d06e63c480fd037152c6427870aa95737645fe8bb50f62322a1b2c5ad07ee480c8fe8364a9330ccc3158336a637100498d47b381aa1ecc704549584ea09f4037928ca91f011c0b242a58f5a0a92a41c62724b151f60ce902aa8f30fac207547580e60682a37c64d25195136913840ea883489c90e420f8b660674107543d8cae1bfaa17c3fd24793a2e2d48c5c9bb3376474582eb258d50b619594eaa8431dec2064775899642b20dec7750379500e2c69402a82f16a4a3a540d8b1a0efca01c13903d94fd6035806f05993a2e6ec8c6484b33a2c632418d831a09629f3c3d70662104a6ecc3d725260e0c20c838307ae0e941d39499084115a638083d71bb20aac2b483290e3d3a06a0d82a88e330f5c74046e787ae1b9c34387189d3f1bdc0b78e9ea7c30f3443853df85c641b29eec3cd24514a4e9498c6527b70e0c9ecc72908414efe9df8b44a79b1a6462e53bfa426317274bc3f70b5a3a5ca6b53b78d32432a9d6c4691e414cfe1fb933ea0570bdc1b04ffb9ff6069481553a3841601cc9064df59bea0aa2824d0491f520b04833538f80da06829c6c3ad05514e0e32486fea7030fcc9a3537ba16242cc35a90aea6c704c40ea533f850a0b3492a80d30d2a4cfc659445b8d3a116a9afc4650cbd4d5e13e827500de) (ReplayFast.packedGroup 6 0x9ac41588091b09343e3828703043210b43168602901301243828703043220242178dc50c5a180c32886bb0d723a4c6878e669b8b10bc38287030432371430186310ca24eec6e8c6b91c5d3716313862b1b8a18e435d8dd09b8b1aec9ca8e94901338446e28e6f0d5e0ad470693950d7658fc7258e1d1ca6509c7218e59101238fab1fcd1326eb1e943f592ee9cdf18dc31c8dc09c1b3704b1a8dbc9b8b1c143818219085a18b4301864f1c1a1aec6e88c9b1b89383670686bb1cde4dd47258c9b1c7d39be8628c9b1cdd383670b93530c0e3832708ce110d72393a708c6b90d763a4cb1a8e2f1936399a706ce111936383272ece771936397231ac2bb0c6958f630586091c6558ee3228d1923e2095aa96c3d52a5958e614e92cc86a30074256425d86a20972b00c67b2c0158de33f867d140d58d63058469263958ce1e981f2ac63191c3298276ac5f2f0c3b39536ac5b1a6c282562b87d2169c8055629879619f4b0056278faa1f5c39b92070fea05b60b6921cac4b16c41fe820a837305cc9598371037123e601c8611088108ae30c822a8bbf177c37147a1820213123aecd1911f21d743d0538980664e22b11c037011d588602d808ea5df1914977561f861a45dab0ece4523c957b6af694b8ac37165428456198d322a42b0bceff08ce3c02b0ac5af292108ae1158442aabb007caae5613aa1e07aa71cc3fd1c7154b6393871aa41716542a1920aa4db164c2db926d24394e16a9686890e0a4e12b08d3dd2c1f4b6c0ff560d85ce1e22b05c3d127a958261e082e70cfa52a43c456078b0e26da205c2e708151f3e14087cf1a9158161e281ec9e473c8c23b8471222536ee2ce8dba9aaf50ac6ab4d61806e35820c1c3810305499e1fa92668ea701043a95527878a549ab01c3b300fe19dc1d082ae93570fdc4d5475f80be1d7ab00c5851a7d2f261f88bc8abf30efcafc55ff87ea237a663c3e7198d10f62d2843d0b751dce29e8772abfb0cd49d78332abf70f240f755f9a84207ba17cc14705f157de88a8f0308d64482afad24924fd32de65b83ad055d56e6adc85bcab7f196430155738b4e542279dc8170b793abeab995bf1d5e04247a9428f851e19d2791d11908d644926d1cda308953c5e8b28f171e463ceaaf9cf071dfe11a478055f18ae6159428655ef87b61c7aaf6d5af10cd57ae257905aabd30e941cd8334abcf16941f5900aabcb12bc7b355e382520592aedc2192bb557862cf871eabbf0fac28240bb81760ee2ae4d5c91401577623b916e99ab0f2466a519f886617fc2fa86ff0a6545ee1df81eea2cb45948bd846b233d576e10e82aa9e4711a4791516588e211dc8b2497f8b0a16044bf55d98cee01fa17cc4d905f10b6e16d8ab505be2aba16dc2e505b62b12aebc1912055575614e829b1f31574e94e84490e7618a419c55d18c3e113a57bc5870b06160457b4da380a2368aae7c5830b02258248cc5a51231056e1ec815b03e556deadb905e8dd7142c28686eb089957360b79504ab0f0e1c0ac9586ab870864ae155cb818e2a6aae4c53d13414fae9f5887505b221ba9f5c2e505be23da17cc2f927d5571e1f4840e89f716142c3858315f903d600a801301e913ce27d84f28fbf1f7c6ba4e0587ae3812583c5850b0e160458355c598ae2e6c68b8aecab87086c13955c18e6e345aadfc107020a3a92adec3bf077a0f0455f55bb9f5e3d9c0818edaab734a240ff55058b4e54140ff4e4181920314552432387d2390218cc3230631368e1eb804f1b4556de7b381091db556d629c853d18e156cea0d833a9c470f640f092391c460ee2ad8c071022d414e15e82b920a556be3fa85bcaa5f54bc50655ad8be6179c376544d8782513496c55ab8b4e0fa4ad4c5bd25120802ad3c63f0f4531fe2c285830b0231faa83c5a707d2541aa4cc3370d963956a4c8e549d1347f4901828507fe3a22a34c59d19fd397e00f801302d507f61f981df03f91f0e68b877b0f111eb6067867f0f590d361e6920728d2397a15fcd49248a36b20fed2030f861f240fe82bf06995696922870aab471de46994fc38d3a3f0aad0c2f1062907de0fb86f2a4b3186c92c4d1f90864b8468f559f8c561bba6a2c59d1a8956761be83830605566e313823caacf559ca3a55938b3a142aaa6c14f03e50d661ac954caae73d7c76981031f51533600a94ccaad7005400980f6aacf009400f80f4aac709d413980b30cc9553609586d284670e1c11980a704e51b4e3698302aa6b16a406c8296a7bf166c28441838306559a9dfd22710a14dfe1bf8420883b0e0c20e4e398b6638e2985c1732ad50b1e1e883fb058d33462ce83dd19a10d961ff836482ff55340bf4e0987821c2a3dfc61725991e2e7828f0708da3c02368c4d9025e0ec42be43178caa1b4218ac28107860e62177c49b26fd0a5e353948a82ff4f7cac993bf05de33c436b83e10b3e1c0414b9573062a51940bf431583c20fec14283b9024e104a0bfc259184a558c62482f12ade2ff45b2817f1c120e3c3c387bf2a6a0c5a14bccf107c25674acd83fb08360db41c48259184a1b5c5b2930b18922a5417883f703be4b9c3c387bf176a322c1e1878b07320a5c18a559b97fa566c5b2559d87c255caacdc17f05022ed2acbc6af0cb5564e17793df18ca0f849e353df85de565c9ef93be9d3f0ffc12683f70b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x8d611a8ca1062e0ec60e182631b090c5e0e187050e0618dc23883b1085a18b497283170e0a1c049a784950d721a2474944958e0a1c043448df68763366c1d88e330c56070c6f287030d7638ac35c8e2f09135524a9e43b188e24e1c18bc82b08e218dc74d41c39ac608d465083b1062e070c238937483870c5c3ce882b0f3e49c41d881c30cb6125424486351bca37bc6848dfc8c6b58f4a14847908ee1ae469644958e061c0442984950c69214e31c935f2539196e1d8865b1a1e214c246929c90a737b471f86510d72399a32dc3b10cb637b471f86b90d76399c6948e628cb7070c24483170f3a20ac3d2836900b60ec431c865b08ca12046f4938919d5196eb1e865b08ee197a32dcde51c3a10d46e8431780b60ec418b846508ee11c494e8de51c3a4d2c21a8e2e8c6b182473588531ca50c5e0e187030e0212541d883170c6a196c02d83b1062e359c41592cf2696210c15a8e2f12764bbc70e493b8e0a35a232dc3b1062e359c31a882f06d2210c01c82e32c4118d6b1e942889131c0c3808494862f359c02d934b062e399c24483b0892b0ca4acf43178762016c9a58317105e0da49c48cfb0913210c15a86ae862f016c9a58d0f0c5a014421683b1038609b411a87050af21c0c1db856f0ace1c0410c86bb0912193c18b8e931c9e39a473d86911052386cacf8e988913343c24a86510911125668788530cb512266878843056a565a21ac705076a0eac328841ba8564b221d8c1c304da36120e1c1c3046a09ea0e1cca71a96125411a83a30ade0eac1d885750432188466f84350c9219843238363091214a4658841b0c6a070c5418c3706e6313a0e1c70307461c041d885470386395231ad211189d12261d883ab06c608643108cdf0912505431a8d0b1cad18d62378cb100a20ed41d183b11cfe39cc41984ff0fca0cdc1578cee891332c46678e58886b08643108cdf194e352c24a82350e0a1c0c1d583b11a1e180c21a8e1d1b8200e431a84890a420d8c6838e568c6b1c0c31a86ff0a42064465e8e428c6b37041d583b106c6395c97b83450f4a24ec1b48d751c86126471f4435886a11ac665863507620eac1b18d071962377a31acdff1bb6552431a8e9c999710d423587030dfe14840c8833f1956372465ec1b7116132ae99e92ee886b1c0c6de8645195638dc37f8521067e12249ad9351086932ae6aa8dbc994f351c6a58495046a086465e8621194e343c6ac4ca7994e32ac1da83ab07621924323836319960b3c6958cc49ab3337c65a8ca70e0a1c0c3018d5919961d1c29084888e8f191403487030e8e1bfa6accca71aab0eac1d886f7068a0d8c4a14cdf8e0a1c0c2178cde9a9f192c13d4d4b9962386231ac6990c69351e11a865d04f53506a1f882a9a5b390c7128e7b0ca2343a24ac3b107560d8411a856f0aea09ec12284950c9614ca685c3b507560b3c6f48dc11a56393a667ce3b08d6333a24ac21907620eac1b0823504f6188412287050e0612543014d07868a250a658c3a310130eac3d1c70108321caa24ac56f0aea10bc2994489891232ec721846b1c4912262448cb108de3872244c46708ea32d2122c703270508d6130826b046a119412288091a0e5174244856f0aea14aa244c4650a3a342c68794150a3a342c28084950c9e39bc90584891b72378469687a31a81122638087290911342e1d883ab06c2352c2348d471b7a381c1a18de51b7a0ed438183ab10ba0b3c6858e2e9a970ec41d583611bd21c0c35c885d1c9d341e4048d070ade15d42994d07901215bc2ba852d1a0e35ea6a1c6b91b19341e038895104d609141d183ab08321c0439584891c052026404851f046a202403682451a0e11946a58473274a350a6a5c4651bde1ae49d38e7a9a8737446f24d079a0e08d2695c3451a170aec5e94809846a20241224845908a35da683c465009218b42264d059a0a11a42368e249a0b390c2398e1c908b11b46c048099aee1194234929d1ae1122635c8ea0848b09bc6c2423584de08d424482451c8d122611a826f1b8a09846e6845da59e4bba122c26f04c209ac11a8df3085e37143ce8e0f1b9a1c142bc83b70ade159c10c8e111d0e18fc15d824508ba0d1418b8e8c88bb3a1c6f986270d6e3a0a11acdc5259e1e7413587051ace08d4683863926fa122422e856f0aea34144048d590a5619546a78485067920262b785750dee14b2244d37d0c7220246a18d05108a35641a2935b048a352c15d848928563552422c51d25de352a404c6390e0a117603293f3108a091c9a58e151c2e0ad4685423584c209ac6b38809105a49c422e86310c7208d4737445d9b8a359c22e8d071a56149c967879d2696091c15a870508b24eea695c26b1ad637143ce80951b25341e1308d62846b098421780490e0a1c0c2b385750432343c3018dbd0c5608d46eb8d071a5606fc092851f2789117622e85271c194eee6858e4e9c1b0984706445d84c21174706cd7700d2358a22ec26104d611747068d629c231c149b94e0d9ad60d146c9445d84c237143ce845d048a358a22ec2611ace1c1415a845d1bb60aec6b48e9c88bb09846b18dc51ace0aec15a88411c1a10bc38287030432117437c86030d661b0c3158e989c1b098413583b107560d8c61b4dc584c209bc4158dc51be636e431c865f269e182c6fb8de5193637b26e2c26f04c2) (ReplayFast.packedGroup 6 0x128435a88dd8d6e44b2250d5491f3644c414f84a090ff55248e391bf0d7244ba250d549085a45d471b8906893f127c216842f094209bc81f85fb0bda1a34aa491eb122221b6150829b225d127e46e849f0bf617b4346891324b617ec2f6868d2a9256dc43f887310da033c8f553bb88621ca29d6c8b10a7225f246ec49f023122d647388b51a2e23729c3c729083d4e0e1fa86a701b2505a9bac7450e15247e34d8699123d4d461e994e0a69f535caff8724a68b0dfc9204e998ac214ca45dc3cf1d31225e45d8896a67b0fc428252e59c7e549a4b6cf1f12da3cb2971c3d1247d278e07789e2a5a703bc90652c9ab4a535a95ec3e92c1938ce1b6940692db11a47a34913a14a38cc489867f12d94ab61c4876c8eb701fc3ad8d64a4bf420caf290a4a4bb17ec2f6868d2aa622fa924ce1904ca4902918c38d1b5948ae1e4829f03dd1eb61e487aca4233e5c2de519f83860ed41d182aa98ab167462a5167815e13028b2c3e9077e48c286ac3c10eed3fc62c383bf2c55375e2168dd7212123462c3858111a13f962388f14837b500c09c81bc9f3f1d9c206492bab82205a48ac97511e64ac449348bf925623f468b88be917722eca9389149f2f168c2d388ec9f0b161c2c188c69e4b1bbc67e86ec9e4712a4a2c4f19885e16cc0c59519233d3b7e016801b07ba51a40b481f29d431a6c8334e9d99963faa151c28105ba0a8a74dc42d0866564a74cc37727a539ae1e78e6a9d2710b421986e90b361442746d0711daa11c483b4e8788d63b7a742c73102fd3a0e1c284209cff10b42198e738b36142a737c70103c2167c915477b8ef607b2735c2f706ee0cda72ac3c125c5394e17b837707f20d826ebc42f213e375c23490be9c8f258409c80cf112538fe93785be92c3258409c88a29bbf0fd421e4d8b8b4a52e24bbc1392c25150606b8fb4886315042cb8701086210cc4bb85af0af925de011800689cb13944c547b9897e19922fad25d0f72327a2a0c5fb0bea1aa471f854112ee1a646ef8d8a9c7f15044bb8699085a17ec2fa86a90bda1a244b691c722ea38de2578f9a9bc316bc2944d8ba196362c6f04e338cf619f44834e2587ee035ca0b4e218b5e14aa6ffcdff12ad38761fe94229c37449c86a82a11f090bb614d82ed288938661fd92d29bff37fc70d846d1c3211942fa85ed085a19948434e1b885a386421790809c3337fc2338473085e375c84b4e178b32174a70ad12508e6444a708c29d04ad383e14e963a9c1b100ca894dff9bfe375c8574dff9c1a10b46ff47b78c7e4fca176c7b705d9383621790949c0f448c89b8469222d380e8578dff88d242126fed11708d6448a6fdd16508de11e423a91669be7119c2368f18845701141154def885a10cc9ef4de988e63c926f2d085212a11ac76e4dc58b4e0fbcadc4d0992c214e445144e589ca235a4f1c4032419150627287070bf617b42a089e30b321a24463867b2149278e2a089e32669254e34c90a68a8337142a084e51a1217ec2fa8de51bc2254c35493b69bcb37142a089531bbf17ec2fa8de49b8b139468485fb0bea3714463895d0b32377c6f2c6a90d3236326e2c70709ca34242fd85ed0d1219ec6e24ddf8bf617d435484bf085e008c2188433005237842be909f219616c425b80f71f7137168638d891bc134260f088d68a8310bc216854089cb10bc21684e51b8a15066848de51bbe278c2a04de5885e35dc2348dd71b09377e6ef8431086637846f285c50b9615f26f2c42f1bae32c26f0c4310866171c2e6857c9bbf3424217909f08ce278c85b4ddba3e250226ebc4651b9b17d42f686649b7b11dc9d64d4b9a964f726cdd5f51a2d35be1bd95d69ad7085410b83989a570b849564d0f8b26529c65144e59b7a261427289e39a1e35e46bd8d6b21591396272895713c612fc99a44e59a56366c6e684e512f9278e6958d9b13c637342728d6e9b9b42842e690b693c7278c6e64dd181ae32ca6e6cd2b1adf37344b049e39b3613946b784310866278c7cb85c71f3d37366f188809a57255c6e2854f1a553726201820a9b8b26146dec9671b3636f440b8737240e21dc2578ca29b7b164c6dc44b3818e12ca6cdcd09130a366c4b34db99aaa16f26b7cd6f110d366e1e685932c0236b433d855d294d35be06389669a13366c684842d0b8e17346b88d6f2455366e21690829ad7172c2e2922a9ad335542dd4d5987d610326aac5a312e9352e9248ca29a5710b421985951a56142c6a3c6d71a5b04c472d4d2b885a10ccb0d4d0f8b9e365c2e785c30b9236649154d0b9d0a328a272c4e309ca396a684c42d2121341e274844299f7179c2f8868c99d7040c0454cdf9e4657ca667c3cb0cfa16143854cb199624282665cccb1fca138c7f84ccb89ce13948464cbd8a16528c2864cb98c2658e2658d0a308da424a653c5950ba12546210841907aa1ca249dc5972a591ea61e687a91945214e2a7941a8f4f0aec421465b8212016ca004435a68610d232bd34524be4af231ac05d006a06c404844958e06195c1a986fe876332e42358e20862f173c3808728849701f44a842359cf61ae46f7421384261b0c1a585e50f4e092a0e1c2350432070c18b86270cb2098c1d88df31bee1c1435a86a91bf50ec610c81c3062e189c32c870507621aec35c86a91d2508d611a8d76862f1c14381842f2b7d)) (q (ReplayFast.packedGroup 6 0x331435b8cc08837192c20d43558e0a1c041aa8ded0bf6399a2ffc6b71ced17ee35b8e628bdb0aec31f805b27fe588a122cd99048a0c5c6bd42459b3209142ba856f0a510ec634d869917c50d5630d8688848b15bc2ba824506aa14ac6bb801b062e091419f86490e0a1c0c2f6827106fa0ec4987861f0a86180c00c844e8bdb32ac6b1449f877e161cab981ee887b13442a1850888670a1448183ff07723264039800688630eb41cf8332885f403476a81a51fc510b6af58f5e8047006c313953c80371ddc4518023085a10f424f86f70bfe17ec1f58431130a006c217843312fa1604a82816f1d324892011c42d087a127c37b85ff0bf60fac218898500463e5c00d88d10b76541440a882102de480c3ec891511ae225c45f8c971285127e3bb8887003510b62fd83eb086226140118f97003610b4a5c891910ce1fd42f68d45093d10f63bb801b087a221e2a38dfe887b1bdc21e8431130a17ec4a1897d126e16041dd836f2c5d10f600d842f032214bc2a38887087922c693391ff256110f62fd83eb086226144be8975124e160421e4887885e006c0c8852f0a8e17fc2fd83eb086226140118f9712fa24dc2c083bb0b76205441087d9110d225e1bd93f0910f10343e7c36d06c91dde2188985003610b421987772b9e36ec7c24777886226142fd80231f2e16f440a920323fa23342a6801a8bff008c47945ed8862573c4c2415f8ef247f4aaf40239e32006e463801b11ae008c29a815f18aa4eb20afc0230a6a17b49d6815f1d3517b62fd88970bda17fc37788b51cde16cc3e7893711e6480c1dd87d32a85127e7c28bc2805b429c24f90928047008c016894e89cb1f6472a41e987d616942c290d4805b006c44b88d7110e22c40f081e913161c04016897d0b022f0c40a882123fa1f6427283bb077a24dc48882eb23c2250c3e6892724ce25d2272c897110e22c40f4898b005a25f42c08bc310421f64380801b11ae07841f585a50eee103416f82e5116a0dcc49389110f9a250a0f4c3eb0b4a55242c283c117861ddc41082df05ca1f6449389111caa515c4a1402d8036235c1f588e7116a24dc1dd840d0fae1fd45e1858312cd006e01181e9120e006c48488170e6e253c272876723ca22d40988e92803714d4272802d003639fc6f786e902c524262c38d688ecf161c5e18767117d241e4588907027225f2483c5fb275a161c8f28737102e35a247ed3c3102d23b607784032501239e0af8e9291c30eec1ba840c887b1a9c21e48df8806518246ec5b313c523361f5842f29721bdc297816f23c6527c4764897912e231e2188984912f16d444b80230e62375a44bc89712ad22fe1df8d58912f02c444b48b5804622c44a78375126d22ae39890ac912f008c21884652a9210bc21687312196424484f8ee90072017431e8101251d220635c906c90d716d439845fb8046253a2dcc0d30b71008e4358431130a17ec7cb85bd102a1fdc8fe80232a9222044738d4911be4c0c06988a711d922064358431130a17ec7cb85bd102a22044358431130a26ac0114881a3fa247c9a7486b804610c44c2857f0b0e160c67f88c68bf717ec21889851aaa0ff401183d1083221ac3808f850b7a205440b91fd0e6e35241c483831102225a435c43100461ca4ac045fb87fa008c1e884190bf617b4435925b0d12008c9618ede914f1a64a45489385c60fd4a44437787f20dda445c5a51a9122061fd802307a21064aa48873050a00b42ff959d04ce21fe3ad83b890f30fd4b16487387f64952435c3fd19fe58cc2b0957e8b73414c82444b78b4a16f2011c4b711ae10c44c28023096e16e443588ab0b0e22d440b87372a4e21fc43c8873079207b4a0181311d26220243fc431130a008c25b85b910d6161c45a88170e6e20548fe88ab2a02549c47e858710fe2424485949f1d260e34a39486b9126222c435950d114d22ae25b84e4914714d46ff45b98b7210c44c28023096e22ac2728587116a205440b91fd0e6e228c449952711fa3a4c098890903da0e34a4f48a38862261445585870b72008c25b88b5102e1cdc2728587079207b40988e7f0a6a345c92e92e5114522d62188db9130922ae25b88d690ff500c1c683c9293e24222dcc4b7004610c44c285b91a12006c2fd85ed0d1a00b40b2842d10fe22ac7f6953b211122ae2fd85ed0d1a21fc7f68f6b1c8e033c485487f90fe14e433f890a90ff19fc44945b98862261443f8d5507fa12dc2fd85ed0d1a234401185b9102e1cdc45588bf116a224c4458d17114522d634c88b4917f00b400d81652a9210b47b6908b1fde12bc4b088c6916b2344466895d12de242406789769157552486085b325a6247a43fc431130a12dc46880232422205440b920323fa1cdc2d2887f11ba22d41fb8cbf03fe1bdc0b78377117e22aca5a88cc86ef0ddca0348abaa4e54e445548dd91ba0fc41fb88e091bb527c4ba487f886226141f183fb123e141225bc3d3096e167c0fc47cf92ea221c6e888f2896f10c425b891108622614250897f2422205c9038ccf131512de394959489431674934421186fa2542014c3f50f9d008e10880230862131a011c02327765192011c0ad004600a41ea94e1247e345224fc4b71f5d084624f82112149127e24f84a10cee552435d9308893f127c6e644a1aa9223748e0449f8bf617b4346849f10fe) (ReplayFast.packedGroup 6 0xac0df81a090eb0c5469f82d70736087c10c833507f634544b488f705d221d24b4c2dd05c621ba359c2d707f224fa18ac2d7062a0ff4477431585ae0c541fd8922862b1acc16b83f9127e0b5c1f1893303be0c52359c2d707c616b43c3820107f617f42fb821b0d6616e218ac2f1062a243a3c0c78103e10b5e16b87010746107c394890f23f217bc16b87010bfa073434589690bde180438086ef0ade159c74a8df711f6153c17485d1097e220a69fc3832b111bc625f86f085af0874010821f05ae0f5400383b89a2b17dc90b83830162570a684cd5d053a359216bc90f05ae25a633e867f12d1341668282a1053e435a682cf7b053a3e2a47dc98711f624ca67bc0ef05990b5e03f82d7247133ae86c910d05363e3a47dc6e112f10b5e1e788fb05ae562247dc3d3079e0064015841725f224cc2f786010dde086499542d78bfa0b5c30082191ed641e48208cc11bb223ec18690c291330ff41ea92389113226409f8888919f04dc4674897912e3792671c5b10042009c9d8820b080603e2187c737240e0c3c914903899bb17f42f783dd19af1a24aed4947922e0b8c08085fd0bee008401380f90d5a251c06c8fc2999b0bc41b794be996b02b4ae145258bee008429249099a1a489c47048bd827204ec45e48b785be4122348c16f2aa913fe1e2958a86c317f42f7821f04321a4445b83610dae13fc19a83db1eb61a2c7b5890f0fbf0a747af44ff92660d8445b8691043213fa283c1e10e020f8491c44ff9eb60c347b043618d220d841fc840107fe0404aba821b1eba3d4c65a8f5e86c3333445b86910bde086c10e8601043e086419f836306c233647ad8f5d19ae3d849c885070a0613fc7ac8f630c661e443ce935b0a4e3d92283c691003233344848cd7043a18042f78cd9116e087c10d836107724e447b08f5d04323d6c7b485071eb206d40c888ac8a0f136c19785070dea3d8c0df80450c323a9423a87df26c9242610d88b7043e0d8c2f7860112121c04792490983c217bc00c821d0042087c013890907720f8498b4ccd8d223dba65ad3eb0572245a45bc69106fa243c4a582e51ebd224647d8891026e22da348c90f196a1a42662c69912e11a4648785fd0bde08643488cc0996b03140648cb486470c8c2084cc19976410414d906499770a8414f9036996b496c4614cad814e08bc1394c998dd24fb264bc24d255d274eb1b89d30cf6277262ac2d309120b325f1cdf31e252cbe1fe94da920b24140ff401d803a004c5974b8782b2482a5bec40325a12d4620180ef040d2d363418984965f16c447980eb04112a8e30e92729357374494491e6931713640ca852c930b0f04a54840e92ff0efc0628e912bf51d162c087451a1925f61e08d3e80470a140114977850a4a04011c2cd246e008c154477b877e1dec45f497582621cdc9ee496fa406478a4b3c3bb0b26562a4b0c0ad03b1257690192b0908300dc02d8ccd27251be6a0486c30f22210437c4957868e0d0c8764345a0520d1480e494fa41a250e1cd81f8926f0b9470f9500924f0f84765424f80ae093a48fd37d25c2510a48ac66b0ca2180a17ac057006633aa090c12106820bd43b7817c90ef16042dd42b3a7ba0acc43b49138b5e4e7a488c6290e3d006e00d8e389217006c70249098036388a483c01b1ca1066600d819891e7006c73648e78036372a0cdc01b0335235e00d928491a3006ca8d48cd80364a1a463c01b25f5180e00d8602805f006c01748b5a53217c425648a3a4ea004c9fd417f8e5205fa2efc6090bbe4e5244bc8971db2119c76b489788ea11bc84048878b0a16949ba4845822a02d2413cb6b16fe038458847a38096112a3bbc84f0e8f47f4933464f824a06fc02388268bf70dbca9b4495a8ba14aa21ac7030ace1c042ba86ef0d2618a42854317862e19f433d8b7c862f306c33f8b86839b36641d581cd062d0d561b99204862f0e8c3d142d78c361a2a122c1c305ae367467182a11bed08d65a88aa3165e56345a641cd839a09146c241cd848a070c24a81cd010209da0e6c1cd1ace10d46a141cd839a364c6cc8355039a193c6b384950bf61d1c2368777062e148411a43178ade15d418b852a8eef1c0c2b78575062e39f4980885c8e8f1c0c2b785751cae1d1c42e831726011d1e3a38dc1076a0eac44341cd9b320d546b3864f0eee07344224887859e393c15d8b76908b0c5c6828c9b0d76392a3a3c1c31b4a1c0414e868f1c9507366b383551b3211b40e68317038636a414e8886839b21142fd81cd0e8d221e72e8d048e8f11b437b856f0aea14a46cc83550b9e1d1c987838317091d1e5248d990ace173c9878bb525ca49a455e464f9ace125432786f706aa36642b78575062e14a2327cd931ac635dc3a386b90c9e363224ac265092a32823bbccb508da0c5c65d44959b320d549a1849508f211c418b8e42892b36641aa8495062e070c6af8d931aee3604306936d269a4d4a1aac3551acd1c1694583790de917fe16586b285af070c2ff82d71b5d17fe14e829b19ed17ee0e183b507460aa21aac35503860ed41d187011959106e0e18d5e86ab398c35d8e61048b099c12242d7853e3372122cd990e0a0ed41d582450c96106c1aa831727fa4cc433282710c36359c2fd82d70eee11d42ff8e7a8eef38bc35b8e2a85af0eac1da82d71ac6363415d8be48bf7))) (q (q (ReplayFast.packedGroup 6 0x41ac85593fd1ee20c2c84e445d84ce41f2185c29b008209a4773810900ba099c83e845d0615184e08d876888bb06dc0d890b510663fca1c9c00d20d5044e35c90c8801b003484e81131dce01c485588c9219249d435c90bc8227003484e845d211e0e4c85e861308ea42d4855851f27fa40647db810702263dc2309c45d211e186402d84bd897a3dc22f6cfb727fa42aa1c9c45d211e003484e86bb07261ae486282b51b06432222ec05b001a427422e90bd0bda4d2c9be90c91f6e50ac306c47b215517b63cf929b283a3dc222ec00d26ce42721c9c05b08ee210c3ce860c8227011415c9445016e1d7c3c8400d80d211741c9800d1dce11ac23790ab211e42d47b88d3921924d2c35b879f218a4a6c0899411219900361c9846508ba191403485ed211e011423390ab216a0034138907d0c261e7c94d8cb904ae50248628291219a33ec90b4613848e34649f982b51f6e4064035939d259517b6680845c872711743228069044217b477390ab001a1274309908f193643141568f710726089c4e887910f3a0b8c123461388ba17b47738453109218cc138907c8bdb11743228069006e3dc425e81090cb6184c2f682b5218a1e3c864445da17a1cf47b8845d28391cf685e8645044208fc232847108d211b477390ab211e42d40068f7100961cf4a0e806b0f223edc3ce8d188c1b00dc306874f0f22023c17492cc801b19140868f711f6e0a6c01e8d192c761e7c847929b1a02003485e46338fce3fcc319845d88ba1e423f3c64f0fce4bba424d09d04e24064424907c99773fcc327882c994f0f84af049438412081c2b08942993300e423a9358931711d49dc497982360d1c0d3817c92ef0a14481497187be1c041ff82852c060bfc4bb4969902a16f24aec3bf0fa61f54901873723c606a40f6486d90da3e1a4accd0900fd24fe10e8cdc9267151c64c49238086341a48ec46f1be5244e02d9388921f150c48948e58b66262a21ec5950879236e03b8d56919312149d347fb838636d23a6c5a90e9915669548da2897b00f4a1d431983860c62162c3e70ab2156c25e82c50ff60e3c6d848b79f3e16ea10fc95d102908761ef8d45043a087c01388b38e02560a456c93306ea22b23dcc90f0d5717f42f7821d04320ab415483df0d1118061ee82a88bef32ecaa143458bee17bc3dc43158bfa17bc66b42f3807a0bcc9664027868a03dc2fe85f7004e227c355831520ce3a8445b43158736087410c8314804f03dc1cd8923004e247410d85fd0bee1aa416880d31166232492d860091930f8c1cd821b043a08641df8cd5081a1f4c154920323fa236a459c8e524022562300c8c9240222ca013c5fd0bee1aa410d8021004e03fc49f85b98b72180249fc5fd0bee1aa41a2821d043222dc18a906692470d144a5491d86da25a246dc8cf11b50c56154831491df1644afc48b78d322472358c2e10d62536207bc883068a252c17580f70202379a44cc5a52a1118067d38fb505763ea2208c3bf2c3907de1e2887081ef180407b850703ee22dc1ff893f05d610443e991fd113122de30082eb03ee03dc28388ef080217dc49f85fd0d560f8c20887d323fa22dca4f891c91df03dc28383e311de4d1c49141f781ee0f842cb81f70e3e19dc300850707c60baca5d89708c031804393894a928f0cac1c5460181ee33c42f7860112961084a1694630de507de2f7860129de07da3b1c763252915061ef82a8868b087410c83d505520b5a07bc3452a8e0084013810101ee25c44778cc50a812266aaf8970868b0404380821d043e078c671834511320ee41028e12913304042d880270736488c6f84345868a078c3808898868b252c17583451173173c83643458202165c2d885d30e4e551c10e80210432009c91180f9041a0aa41a2821b20ce3d7c8248ce7117122de28383fd056a0404010802701f2086c45b894692eb3ebc82782c1214d22e634d88b891f7038434e8fd28a4b0efc2c881ec8667234c4bc898711f60ccc292493f915a0dcc49f4333880e0864199839b07d6350c4ba46b3880251f2292c9870a4a234c2f780190056180435948fb930e149446985ef003200ac3008ca70d671bbc0b1920b11f61acc72d4ca7930e25e46aa88d292f3234c292836d080e22b468a83eb11ee25e2484c5a9297122a636b88a88a4b242446983870bde180437785251aba261a292c54b0b5e165421e920b038252442928ca69abb25e4ac6893292eb164c1df840f12ea51326aac3d706653516aec95da992f0de464b4d438436087418a9547059d25d636b87d512ea0ce2199c21f04320cd46a383329a7f16c41054d158e56518a65dc7d3240647f446749698bee56242f795c3016219924abcca70b2a51aa484c2190bee17bc10d95628fbf33047b5839399761f7c7ad431392120e4c189492f85e20c4a494c58525b123fea20840c91ef0efca10940c919f32cca9494d69187169c2c3840d117b56bc3eb48a98262482a44fc21b043a100c67b48898b4a1c9243ac8c3113e549c494486f8a7221da359c6b3111222a2359c8bd119e24ba1a2c34505d60b9c437434590f60ba447f4315862a23dc1738916862b0b7417088fe85af0c541c1860105ae0fe42fb86ff0d660c541fe839b0436087c10c833310ea570c4b48d1512ae0d1481149578696255c8734d15a21e255c81449698042) (ReplayFast.packedGroup 6 0x9b476d904f20e601cc28e8825001901ce1378edb04c6413c02d905f04da41cc85081b71316420c953807700f63ebcadd81172022075c15c8343132655a44cb403d8c42086484190a104de098c1368edb209e41cc82f8475007235d43a8874f24e21e7448d92f7214e00343658915214a184447c8d1b09b63fa419886f28067017c05b80e4801b00cc85e800d211e00f423b8ee7215611a484e88c921921ae4835403da0d6023482a8033217a1ae486486530176431433585ff006642f404790b5007a42ac240909d0c6e003484780731dce00e47db8ea3049d02ee0198768811f00cc85e86b92192125c019800d00e600f429a8d30811b00348478033217a182ca148073040a3b9a03ec31d0d9d01ce01e8033217a0034847807320aa42ac24d90b5284e42ac01990bd00e6415431c800d211e01f401f8f7080e700cc85e803d00e618dc84e8485215501ce835803d001a423c01990bd00e61ae435d90c9218a42ac868866b093642d432b90cd0c464daa03ec00d211e00cc85e860b105a49c422084db10564b3c01e849b090a42d484e86571a364f5c8668ff3203206fc32781250f364112039c00d211e011427c403d80e641ac417836910561e7403e909d001a423c01e8ee7007200cc85e824f1f6e50ac19e90c90cb21e9c82a407d801a423c01e8ee70066217c85e4073801a423c01990bd0c164c7432f909d006642f431c808c80cf1c3c409403d806642f4039909d0c6e00f482a800d211e0984132904520fa019cb1a92a31975019e80c8067006642f431b800d211e3504b1a4073807a023202ec2fd29c500f6006908f006642f4835803d1f6e182c9be879d105650a201ed0ab021a1312019c0331dce017401e90548067017482a83930cb6017482a805b001a423c01c807300661e941b487eb00f901ce006908f0072017482a846b08ea427485a90ab0a3e4ff403990188067017482a805b001a423c01c80330fba1f8c967875700fb35d404890b50356406428f92ef213900ce019909d00fa406403d9275215501f6019909d00ba4154006908f007242ac9fe8073a0d633d47db403380fa411402e905500b6003484780391b22364c4088d1326b6406415a833f01761fb43ab8d750066024404790b51fe6068c080804d024a50d4866861526ca136c0b4831f065a01447db810720d5014603980512acd02ee02e92ef20a901f605d805d801a423c326826904c6099c773904520d641f401c805d08ca11ac23a909d216a42ac28f93fd20323edc0d594430ea24a6ca04921721990176006908f04c6411430c82691dce41ac03e909d00ba12f203ec00d211e09a4773803904ce41f48358263208a01f43a892712536207465c82572812136c8628291219a4d24868407d801a423c1348ee7007241ac12785ec806711ac31a400d801a3b9c01990bd00fa09a482a407d806642f40068ee7007b09bc1c94033807a210c006c07d217a092480c800d213a01ec953400d801a01f485e80f9208a09b483e826320aa20cc85a81b71ee200cca234249801a01f485e8833216a03e4822826d20fa092c84e824904c64152125c00d00fa42f402793fa81f302ec006807d217a20cc85a804f27f6427440f90cd08ba185c01b8d61061a509203ec00d007a119403e909d0c6e207c86690ab091a42d4423882880fb183401ec00d009e4ebc866860901f2124401e8ee7253a411401b9409253620b42ef94ad218a1ad4864824b263a427403e93a4849711e423890b5213a092c85545dfa53a411407c800d275e433401e8ee7006e502494d882d0f2e20fc18684db0a02177c23c90b4807b124401e84f984c2411201ec4f9216a124407c800d275e4334303800d275e4334a04803d1ee1181e94d882d10521d7a27cd41300190e4e1c99044892303e41b6865d06174a7413a40f9801a4ebc866860920fa03e482294150a0209ac12f90b520d63b9c82a847928520816417836912263dc207cd07d001a0e4c82a941304ca3b9c83580f9001a081480c80590fcd081668185b30e7613e49a1852881f302ec1328ee708e21d7a05dc39320a90036006906a811b4d0c82a405181f2081405d400d80a21244006873c80a302347db830b00a2427485e90ab02261ae432890c880a33b9c855830b217a00348228607092e3fcc01a8051061642f473487552169181e18590bd001a411435c90c90c5a182430390cd218a19ac344870f21a1044e23d833c801b02347db830b0c661da48628ee7217a003484e847100ba1f9a006c00d20aa42f4089865905964c62319d0bd092e326c855408d8c660234421cee709231244855408d8c6611940469045061642f402b87e7a8623dc23b4c6bb217918ce0469045061642f43b48ee700ae3dc4a1886330d7211c400990c9274a42723b4c04b0c651d7e9a1909c8c671aec99d90c4892f1aec862408d9fe6023401d8f70811b023477390ab09224a72046c62d00a20c2c85e8ff3020e02340d8907d04be41549be87a506d25884232844c811b4a74046860d2139023694e8465123e415408386bb011a431469a90c886173fcc3198fb720d60c2c84e84971dce00d4a079055001a4114953807b203233d432d430ba0d63fcc855848f1ee21d7c82a929d061641123afc48f001a1cf694e90448cb709b483e46338c664114855848f253918ce7f9839320aa)) (q (ReplayFast.packedGroup 6 0x8c981400589da16940028587085610a4a928f3a85bf0f9c16f4005896600144c1442787ba104a002c00511a9109630e861b194d0016002879682f31094a754005884e054c21385a5000a14d44bd847d2a260e6c1f194d503f2158c99986f70e46218443392070fea34340bc892c88fb14d423e92250ac2158c47885a50b0a10ac21481df07ee1f2c430878719c911f625085a50b0a10ac21487ff08f912860ef88f088fb213c6868934804f009ca8a814f028a1d52213c005115e14e44bd8707096633f421388f12a3212844a0872d129a0e2c1b9907e884f16942c2842b0852077c3ff8968884b16cc268814d02ba0e5c6bf819b005e117c30143978b6616744a7400591aa13b43cd8585000a0e5c2128761111910961cb85850b4a546444d8425113a387406985b7102a1fdc25d88a4884b0fc42d2842b084e10a49e889190c0e35f46b983470a3e34ea1cbc5850e0e1694259842b08520e5c4788ced0ed10e5e2c2876087230f740f940278316009a002c5850b4a10942158427085200149e88d6d1afa35cc23e94132c6500161c8894d0b0a10ac21285a50b76205c40284eb10421f6421493d1072e246426d80050bc2181c72a86f91ada506c6ad4391872217744a443918b0a1694215842927a20e4444385dd128a1a0ca3489008bbb161421584290b4a4f441c885bb102e481c38488210fb20e5c48c85e30bc217743058e5526d21b8a3cdc8d50f2f496c4c44769a7a21cb46ca4761885610a40ef85a727a11d7e93f82d9277d052e26c819502961d8225dc4270852168c25d475792861d5607580e7005d196e32d84010b3a48342b684910b19196e07595108c0f10ac21485bb0c0e20541c887fe8c170eec1ba8607885610a445b839727a1163610c937889db260c259c4b30a8625ec25986070b1a16442a58535084a10ac457813909da200c0ee842b0852196c3ff458d8c0e0774259854b0a8614d4212842b0852257c450858d027213b4401875512b5181e46a8ef70ead12ce3ab8ef712ca16bc212842b085212cc3af86070cf612c446587ef0c161d523afc5af1312195e2cb87270ba512ce2bf84b30ba5182e1cb8656896712cc3058727118216444a2460b8c1623642c8896a8eaf12cc4a647558b521ffa3a8d2070e6e4f74454921c81cb16bc07244b3896625923a7c1cd0af91956226843c8c2314ac32a833c896712cc1f4874e896712cc30883eb0cae232a308c9270c211d3e32b89728c23262421284290cf6163c1e094a71b5912ce2c881dd09660fac475842b08521842327c1310c9d12ce1df84b30e9d18462d486108e9f2214a33892505c247d44b9473d877e0dd49cd8d3282f70bac0bd46ab85c20f0435540738a9201cc2eb85970e551b3e34c901e8d571a74211465f888e548a32bd49f0ff2195a32dc5a912e5195e2d4842708521a6425c4607884a10a4303464f8dd2482a259c42508524a542c884b28c7304c437495f08c6b1a64a0b46338782550a316c2eb0b1e19ec4c242df85be05ea309c0af03a118463fe949e8c1b02bc0ea460b8b26163c46246098cf6328a303c67b1a1d180e2d994908bff0f3c97445fd869621022fbc2f706f236cc98d802e8bdf3fec78745ed87fe093416785f7075a0db474f45df8bbe461c23591aa8bbf11dc238916c8ab711742ad93828a5b0f7491b4507a0de41dc234907089f30f046e192d8897b12f41b88373181d12f6534836f14f9125e2cb871e89234f040604487abaa21b223fcc2519221b8464a41998b620664105440b877a102a14cc39505320a5472281ee88bb0fd41c9c6a70a090d8665485391c7d0d562c184b6868b0ef4af3433385ce3fc2196c32d0666287409f8a80866704dc09d8af0865b2b4c531813918210c7e15c80610485007618892dd0451006600c801c8037006400d43158032241a0ccc01903310bce00c88f285af0064473419b8032066a10ec01911ad086e00c88d08433006446642058032180a017c019005d03de032935c804f07cc0fa839b0ac2082a010c0410c25006600c80210bfa17bc49f80270d161cac10c90c720da411c14e87b8804f009c283402b8b3253a2010c93f05ad006600c82d707a2087418a401991a6252c18f80f70032008438082190f72256401583db004e48e2015c8ad0f720efc2068cd50faa1cdc102402181ee0cb400cc94b06660084003821d0e0200640158219004e48e46a183db20da3d7c0b18713198222447f040f785e6252c19980f7043608640568277068a0462179c94b06aa0c7c1b08cb501ee220c1798e2886c3234c1b68981077e10343eb87f50b0e230c2de85a311d10d56a89802711a60cb610c872d130e41b482387b905360a74685431f8d560c7c1f582d707e224e218fc2d706c20fac43d83f707ea238c44f891685e70b943dc424b8cfa092a162c69d01c20b14ad5424f8b063712125c5852411092605b82f2840b21d44b141798b0a479a07cc5851309039626885430a5902ee0708a08811f100c459408d87820d52039c549266900f613d804904e900d63258073215200d4046803d090e485a046c47f275d00d682f826d20e6098c827826f1db63fa4046803503624a9c03b807b1f5e40440bc9442811b3fa4841804304de098c13680731db6413c839905f215200f4243851f202233d47d7942b2b4e429a039c26f04c6) (q (ReplayFast.packedGroup 6 0x1444c482af1a6a066c26380bd1af6262c2be83b90e22180a69ad4cd14c5180ea25959c80a316cc44e83fd041633b453183ad07a2078c1da80508633227418c94930c0534c69e380fa8c071abc18c90cb20da22741e8841f07fa108430181071dd209c435c90be9a3b14f45f240d581aa2fd406b8b289a37168ca454d09918e0aa2450d2bb0551227e29c8c7c8efb0e2413d4319913a2284432889d114216d43be924100160fec14283d10e52131c4598d0925aa0c0c18c82a886070a141e88303249a5644439477d9142002c38cc89d1c3a03c444f85b307f60a142da87290e0222cc9328d150e321df268ac7110d0a516a684d2492b75341e10e81d89a071a6452a4cf590f2296a673c4d11ce5339630d954e825f0eb409788c68d5b4c6435641eba5b607aa66ec5eb249d228644e83d1114210641fe85b5098e03ec3578cdc99c70d1c5e64cdda0be3ebc85382bd19af1a645fa4cc5a0be428c35c90a6998308b4218923299770a1c0604cb5a6764ebc38f49178e1e245a48fc04b008e142a356c91f0d5932a6036807129213166982852a867308b419c4befa4f22fba629d34317dd30469a1945d06cd01760cb805c97df353c4a4c27b129209ca450c5b5098e227420a88a1113a10541c48e13299a03ec2d993a3016a56da5e4c4751a39228645080fb1c2522861e885b304160654adb80ab04d622841544af1a14a1adc85340d98aee0362577c22f254106ae0d58eb895a70ff42d981e30416006c05e851a94e74cb475c8ed5036a3b72531ce1d113928762f393c882db1e1c9018737240e20540b649f39c0642524e8d30913a246fc35c91c693a31adc35d91c09063079441849b5a8aa0ab24cfc22d1c6248ca4cad279260e14ba4c5c2af0c4e0aa24c4c5750efa0ee24c3c0c1005d260e2c2858317dd21d6143887481b3135c3be8e790409035606c80d516bd26065e28bfb027e2b3a4bdc47908e63c5210fc21f23cd24ce2cd893292e726cc4d492b1134925b600b92b492d727ac3538a0892d316d46f54559889218a42ac407b89a214a403d934086bb0d7420249658aae42824b1c8170e6e54e45b14533867a14ca24fc587093d226e44d8b6892bf16142c38aee92b7161c2c08ae892b31cb4867494d8b4a57b24a5d4150559230e1ef856309ae1c6c461871c8c23062c2d98611266525263108664811f0a1404749458b0e250e2c18afa9283563463b493f871612f483f4939a126428c23484712106012c76d493580964cea3bac5b50ee924be497893508d23a1a49ad09708ee3b62497d081210e11c476b492d83ca52ca495c38b097a4b12494c3bf0e112496746804b0a0d15ee2bd89b5133e04dc4f9491f85120aba48cc38b097a41d248bc2af055a013446349158b6a132c85049138b4e56a2483c6430c3217f2480d1c5238640148b884e90c2a1b0c00e48fb8c5609da47cc67111e702f425644bd91e612f461948f3897a23ca0cfc19f032e00ba479ca7306ea301a478cc0f18d21b8463148ef9c620aa2475c3eb102a39c441048e99caa0dbc4ca48e78ac64fba471ca0d14221b844fa48d987d6238246bc6a717bd23568ca8dbd1fca458a469c3eb07ea2f22468c5370b7d177e2ef896c919b159406048cb804a1364a2d48c586aa2d5a2fdc3bb0bf522360c7888c91871a1c37948c1990e14e454748af85fa22ca456c5810b0631f2455cc77086e324a007d1fd197e480c8f189291c1218cc361860f2aa2003a454cc5918a6343460448a58e6233c2450c3a72746231a44fc5b308064834105819505ad22762da884689f30dbc37084f889bb063ca4e44b189521374258489b96c622463708b36911b0614017488593d6271c47d8a088eef1ddc6864883918e0ee243dc2a9055a186ca2948758182159467f437186e224ba436c7e714f121961be9240867310c4a4b833890bf08b491982ad0e1e38c2424c01f002605a2191c0d706451cf62c8873c80234ce40084219843253aa423c4c71155210e3438685040921061ff94c6907f19fc35f4833878a07ba415d245296920a61e685930cf639246d6482587ba55323a0c74110011c0e23f869320d10bfe0a7963280671c0c17f4005800a00ca159c0050565084e0028212802300140084735800a1cd2007c005001d200600288008bcb00142f24823800a208a3a0c0050e811ce60028738903f036434e838e869f0fec1e88285069e49021c7c67b05c6108c35f838f071a483a40ec48f0a111fbe33d858f096a1fbc3f991fd10ae48c4a4f48038e7648823fed0910ff3173c84247218b2634ca320c6a30e42190425c47ed8b060b9617283448fd70fac4bf47e7aa6a1fe4933424b8796092a3dcc3c72c011e9e1b98df8893f127c7f881052b551e961e983fb270d1e6e05995328f2f1a9ca3f476d87f20df43b647698b5612a495880e10d4e21923b0c3eb05c247cc6a4434d845a0d32391c3eb077a499c16c91f28c0f1614303470985c20f9c805460d8d4e577a305c6992bbd0b1617082c481b7017c06d85e38e6e481c2f14607a4fa49fa301c0fb1f71178e00283cd0b264f740f78dad023600ec9fc434987ee077c90191fd06921f222f0c7872aa9177617b83791d3d13b62c98779109e48ac65144eb902a338225dc727292512ce4958ce0894316441fb88ef2aae45ea23ec0d32a2910ae2a9860c8853) (ReplayFast.packedGroup 6 0x7fc0b895ab00be205c40287f1129a577c31d81df09521f2c363892117f614e421c455d8876296a008c43b0022161c2c18ac6802310ec18184ef07d200442d385bd102a205c41092030e6e1f640ff855d159d00461f485a714a6225450b8583129a16f4ad58815102e208490187370fb207fc8f2917b117e046c02f89790076030c00844ef8876047c59444398b06037434f8439294a19dc65394eb0dae04c4277455d877e47940d395428877047c43c8583087613e64588c788877160c5ab4439887610e43a044e182360012255d6010b462c92214c2e101f319ec07c434d8b462d7a1a1c287051212b2183ca77256630aa181cbdf18ae047c2c185a50b7a20549018b472562317a15bc60724fe1a0c2ae945884130dcc45f4133850210a208fc3070686047c5f68c790b4604cc2c685bd0b0a1c8c5d341338b461c6427d946918fd047e1838343023e08240998303056e2dc45fb85a50c0d0ade2c185a30b7a20843ec8c010782181c72a8b6d07d62534470840d0802067437b8e3316d504ce2c1860d069a04cc15b84b682670f9c1cb8132869b1c445d74303947a29541818a5c856f205c41092070fb249fc6ea89d484130d0c183811f0b062274a34815b2a320fac0998209056e1f5c3fa84b6856f23845dd8e55178d082652e8a57149a13e45274133aa32056c2c182090c1a04cc2d285bd10421f644708e55180504ce6108c8918860dd41dd85392c5d047e08f82b70e8e1d7c2c185a30b7a205c903813315a249fc55741338b06168c2de8817240e1cdc40a87f723fa12a468b91e5281a2de447a81332bbe2534a9286411c121a7c36387bb09550ade30686d2823f0adc08f8bf50b06168c2de88210fb20d3456886bf07820fac4a688e1081a10040ce86f71c662b021a6c5830b4616f440b92070e6e205425481dd23ca503469981331802382496c87ff0d021b143de883d0dc5047e2c18a17112a295452e81dd0b4612a4aef894d0b7a1a7c3518815102e1ffc39b92070d8e479470492d9023e1a04270862e856f0adc3068b030b060f9c27f8c1f191e16942de834d102d0ade1f385830c1a0adc54885a50cee25f23afcb7117ee366c5644747947a285c6cd8a5c8da72eb46478d9b16051afe5688e5515850c1e92d830688bb0f9c369430786860c1c5f68afb0b0e1afc2c3845c8e3316342de4711877a0b64af346d385b21e22183c58306861b4c35f8bf4856f28840ee83bf0b4a577caf385bd056e205440b88210f921cdc3ec91e5081a0c1c9618a648d7f169435f46d38686160c305460d8b06183235fc92916050c0634e83008c5f1eec40045db902e1cdcae2458d8e8e20521a1cc5702d22f7a180c67f06850826a8c85b302b616341cb815b2a3216cc2ed80d3241a08241cd830103e6066c301c047021d176e2ed879714de0dbc53245db8bb61e5c5378a65151a291437082f107ba532442a458d952229d4535836f07760bc43cb926701a6218c43482090f8e1f640b7932110a10e5e2d984d1072e35fc075858c8bb70f043af415b8b66052c0ad875703361d5418044ab8d022002214c3c903ba0bc43c0434385ba1afa18cc2e305d22dba181c5a30c0d0c0690683a7119a253a147c4ab051d08de11b862f009609da176c27504f6012405a4035913a00d4a49889d006a4fa444e803510ca0bb444e803507f60a141e885b5098e1ca438092411af20ee4181830125aa10a2176c1e30e3200d20dcd207037102ee05d89c6857b192c29440bb817627aa127c04b08a106e6a4d8cb682d3160c43c40518d36377a01ac89d07a200d4698805081eb1b4c44140518632298c35785b502d100d644e83d10f66014407d8051063216d401a80f526aa05a6263888481eb03d402883190b6a131c7d7905f20e6413c15c89e10686093a01ac3190b6a131c01a92791f5e417c357802d2796429a01ac16908ca0c642da84c701ea0144139827b1db63ebc82f9073209e00d484982b90c8a35441274169863216d4263805102d249e40dc8edb212611bc238846b122a428c841864d101506e64fe89e513fe1da44e14169863216d426380f500a209cc13d929d1db63ebc01a90830bb611ac84940f580a222741e880f504d605a403588a082d303d4132889d0712014418c85b5098e3ebc82f904f131e0ae44de89e102e6093a07ac05101f603d444e838307121054028831907a216d417686030b4a131c7d78edb1af6417c808898f035a06948508fe90a8a05a4418828903720af415c90a725e2413a0dcc9df137a06e44f0460380a20c642da816f098e3ebc82f824f057a140635790a6849f279c4de824f13c10bb607a889d0712014418c82910b6a572426589151f5e3b6c2ab82ed2022176c4c781a51fd2140c28090a92106185423b846b2146424c133826d0a3a413c81f800d0bfb190c2fe42ed9f5e147c84985db08e211ac851938b210503d644e80510632101c2da80f5045e180c05582650096132c8278f672106417c81f8faf05720bb2301c89d0712014400b822f01ea0c6414885b50c061194263903f1f5e404476d8057131e330c0d29083009e3fa2301c89d0712014407a8383063216d4ae484cb122a16fc7d78557102a205c66892030e6e263c4b9952713de277c4f88769137d0146a8c889d07fa0f4420c8a63113a0ff42d981e307a216d41c1820b032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205c3f885830246032433f84b516bd048e091803502c22c62402c1610246271a0b0c123100a058242ac69529fd201692d85398b6a1ca44b444b78cf62eba0b0c161102a048c01a85b52406374426384b71ecd0586091853924b6169c40a91fd006a52d40b04539902e1cdc40a91fd024600d4a5a85388f6b05bc06986950dee48ea32fc3ff25d10dde2d18b608247048c32f88368247048c40b92070b0610e432f837724b62da2091c1230cbe2d1a0aec28d059d05360ae814d0f2f03a4076802e8cbf169c67083770f6a169c40a9203256620843ec81230cbe4af45c88817240e169c40a92032566160c21c88210fb2003c2da82850c0231342cf879727ce22923cbc3e911c2169c90192b3180d197e09187b50b4e205490192b3186514b621b94a483c30ffc0f083dd050a14b4019898b18a90c4e95e8ab2835f0efc32f83132a861de40d7896e8d8b182c56e465fa3ca0efc18981b52a850dde09187970d8a0ddc402865f0e6e1f5442a8aa115362a7c1f2960c90ab2d1c1048b3e8cbf33842d1865e86ef169c1bb8ce08d8b1e5c3da8837102e1cdc32f85a30d8a2ab241ec3e911c24af455847b5801e1ed41b047978246003c3cb85b524c624aa41bc34d19c1206640a91fd24060a1465988cf01a60aa4405c261021d1e5e00781230b6a4a7c39895211b2e1f34a2b89770d2a034c2d28ce1102a205c3fb87371a361e5a402c8170e6e2c6468b8aac86ef169c40a837724062bb44f48ae08f6b205439fd1fd2406093446741238246496c2da800f0f4a048a369d27724b61ca22ecc141183d133e0a08bac86ef205440b92030e6e4acc68b8b908247048c0078377155a133c2c18b3f0bb24cf2267c5a5099e1b162598b18899f0fec1e88285099e2da21bbc3770b4e003c2c18361102a480c959956d02822b721bbc377001d15a62b48677106d133e4b880e901da580c45982fd005e08bc15443778b4e0fec2c18361102a205c90191fd0efe1cdc9599555197e0a146998d1702de1bdc267837702822e2a267c58302822dfa1b0c5a719c1048e007870707f61ed42d286d30246181c1b08abc824716942c184a919c2181c40a8817157a2c6490191fd0e6e481ca9281dd079a53ec1fb877f2aaa32fc0f6921d0d8a048c267827f03521cfa3dad1ed07a20fec6708285102a205c923877f1559092e34e82dd04950fce16e828107e612a434e87b49003496c57d42a59a2e033c15247ff814609da2dfc3f52b4114f606480c715790e4e2c38afa801f003c5f683930b0e161463c92671162219c3fa85bf0a7a2a2c92d8a1e8a7b16142c3853d16ae3214456817915f50e4e1fa839318f10ade2c182b68957300493f8b7682c327543038a0a81fb0324ae5400f801e12ac07e816102d20f4c59485b50e524f1a3e3c7df16ed1ef69378ce0895703f40b081690956003c07e85b50e521abcac0906d21961a3c35b90c689572cac54e83cd095505860fd81608f2f2ccc553952714691cfe2df88170e6e20541e693dd24da1f2408d86c306121cfa3b9d05f214e0aec82747478cf619fc52546738cf619fc58d465f962e345c55340fd81fa160c32f88791a3a33d211dc843055e0ab414488c704760812336cc590a51197e07e85b509821c04007865f0b3613440b086af03c60ff42d9857d1c3a082c8508ad3214e02f428f83b1095a24e42f494768cbf16d44b241bb9442345c52240fd81fa06ea29cc9b31a2e275225bc0c701922ae20ddc0350b06496c2d285bd102e05a439b81bb13d62b3ca868b7681fb03f40b041bb9592345c5b841618b0647b42de881523fa1d1c0b494d7165103f6336800f02020f5438085830b6a078c1fe85b31c3a082ca8c80d301ce05bc0ca895103360db425b80fd0a6a14e43b9859b09a2111c32f857d0a120584256941f0ce60ee207ec0310d5e16fc40a88190fee03f40dd87bb0f2d197e2cd865e8f771a6434d8bf48f2f11948598d1b0902126484d90bb0c6e4b5a25bc5830f2e205425b47978fee2a3c2d188a68cdb1abc2c1866d214e1d1e43c87470f0305045fa477390f22fea3afc5a319c11d1e34c8b248cdb003c357810108ca1c040f183fd0b66429c70e820b01ce066c01880a51db61d1c850875f0b361344223857d095a19b492f475f8d3223023a3c5210a3e0034849863b26e11d06ada877315051c660d388fc8a7b14f46364711809e32d2371c8c7130d1b4626888c28d8f0794368454587ea1e5a0bcc54502f10c4e2c3895c84270dd4189406580ca084a18cc2eb06311afe2d196288bff0fe42ff419988020662351c3bd27651a7e30d92528d030ffc64b462f8c2a248a187c3cd061d17d61df88fe8b1b0fa448242138c86084a2aec3cd2c4d13be08085f488770dcc61d43038b0a0f0445b417187820efc57e411f8b0e0efc45b40119a2e2e52007c43b0606004408f8983001e05c41f485a70b7a20843ec88e117da2f142d384ef1802181c5bb44ef8b4e16f440b92071802382433b92c2887319ec704417193062c8c59583eb0b4a16f4303881710422c3c90387d91c12238433b92c31639003e52e8a2b07d61694aef95ab0b7a205440b88212406481c3ec81ff00be003a008c43b0022160c5f640118aba0c0c27783e90b4e10ec2de88210fb223845e2843b17da004467e84ef0aba0c0c21d8bf507d2169c2de88152406) (ReplayFast.packedGroup 6 0x28fc1f08a28887728dc1f08a70885310242728365146e47bc514440994b247bc51e4123881210a45458a7f144e0fac1df8123149610eca8c8a3a887716b43b0952114b910a621d81af085229da0d7c3c1035e0f041f5862d1b5a213c8fe955f133910ee21d8a77143618246cd884f148213b4a8c8a3089db47f474494d914a110ee1f5843b143e164cb048a4309da546451944ed878216b43b0952114a510ee1e083eb0b1e19ec6d69609130a213c42c885b05c247f43a487d92abe10341b684e50876284c4029521142d10ee2c78d0b03da033421d44e594aa519c0778977148d10ee901810108760d9451a443b94562254aaa84e119651026204843b150e2a2c53b83c109ca06be0d7899a89cb0f04a338a530ec216a4542443b8876139453f89a3144e0fac0bd44e5885219ec2c783eb0c5a10e4b048985131a265c42d899105c21ea43ec899324c623a221dc409087629fc5138a97077e519c52e87610b522a4221dc4090b1e19ec21d8a231436519c1f5898505c2285a21dc60910b61f6421d8a6d14e234aca338a4e8877182442791fd262229e4304885b0fb2213c8fe93110876366c69584e5148e498c52c44e5a8ce295221dca790bf634ac5339467149910262048a88885326646f18a1a881310245188a13147619ec1f585911b3626143d48a2905c228b49318a2a881310242148a1914da29d43048d9b198e28fc9318a4e885310a453f8a270b5a0efc2508761019e29749318a4a88530f8453c8a1b296a4914304440987ee102450c8a6f14da29d452f8dbf296910262d6840914fe289c5359619077e0dbc80f440987c2298453c882b2b1d0f862c783c11cea10e21d7c58f0871007630b801c802300445734393877a0b9cb15431986320eba1b0c2e7161d0d561f3842886930ba45cd43158516197a129c379045a48cc2188287062a026412994ae866f0eb41cf8336860f273c68b89ae856f21e45e9419381de064a14cc3f90da5086607783d124824c0c70c924d2496122412f8da08327100490682070ac2196c0c9884b021e011c0fa420f97be499c62f41bb96521a9c5af41af8f822a12007c00f056d05c61f5810b078239d41a482991945042e3e984ed0f1103ce34c8e96801f05c41aa83e1021606bc007843b060e00d45028c3b174a10242d287d70fea21bc6e98c7c801f06ec18381af02e2042c0078355041e03cc0788035140a2e94172821911590d561838035035e042c5028c85174a16141724307801e23740ddc1af0216003c0dd830706aa0eec142923318310d565d283bd060f2d5c61d85a707d21e9a0ddc1af0216003c5ab873f0fa623642ee8c18835f06ec0858c5682e3042c57d810b02e200d418381af06aa54642c3843b140a24dc5d24355806a271458a950d16a50c1e0dd8171006a042c4fc8b9315ca543462841af877e161c2d383e9035e16ec45b87192a0905c6007810b03760c1c0b8840301de083c2d981e302960e4a0b8c307001e100c077820f021606ec2d28c5715f605c41aa843b117e1f545d28c85240e333a1aac28525021a5491984bd203d0c1e0dd85b5001e042c3988b57060e1394495880d07b62bdc1aa881906c1139618381bb0b6a1cc4007810b2a4213943e9881506aa161c57b8ae5101a20f2272c00f07ee1694272430787ee06ec2d2800f021613ec1aa8815060e139690191fd040207fc65f87b50e490d562d383550b750c1e41087d9102a480c0dd810b0b4e0c1c0b8843b2a850e4e1c987010b4a0d842dd8535113e2bec62b84d10b3610ec1f584ff0ef615f431c8c1886c320843ec88170e6e571457d843b117d0d5657d81af18ad0ade0858a888377003c1aa88dd0b6a06ec92d88828377003c085835511ba00d415b8c790b4606ea1aac5b5001e0fec08586d316ae2bec63c858702810ade46e8a0483772e94a858afa82974a041ef924d0045042e0dd84e50b6a131c01a810b0296168c670881710361cdc41c82b724b61d1a15bcd17131a1a64174883e829700d44ce814b0192496c15b8a90854b29e44cc87d114fd06ee2728035021629220cec67f05ce0a920a5c583113206ea091c2e70f85042e0ce925b0a72042c2c182e50a72042c2c1800f0246139401a819d06c2160c1aa88210fb20b9446c820f01e22e140a585f68a73042c27280350b0621942d285bd10421f644ed83bd1ab20e561b989f685930ef41dd89ca833b042c272803510ca0e52085c53924b613942da819d02160324abd410b833a139401a800f0246100c1aa88170fe22af4063810b2a3a2eb2085c35510361d9440b87370b66160c0638871071a141435b810a833b14e427281230b06003c0ce84e50b0616942de88170e6e345c4db419d8e0200d44e785a50b7a205440b91fd0e6e21cc0ce89cd262227520cec1e3041e06742ff82c91ca514e6272853891071ca46f54873934e34cc4e5415d91f205742564865aa32048a272c1230b66278c00743958b060e541de85830b4a16f440b88210e6e1f6468b8d5906e62b821cac5a50b7a20843ec8abd04122e421b0c5a50b7a20845dc84e517210a961de87c3072a0a92091c12306c228e2431d24107a20a144c59265136a1a2412f866b10e520dea5a8a78900b285495e8a1a86c3048c1b047478d1e1d1c85243618b0605045474161aada2862091c12306c220da091c80502c2)) (q (ReplayFast.packedGroup 6 0x16fc4304611815a487a14bc3c90cfe033c14b87ab2989134e5da925b09a517de973878d10ce53645fe44d39902134c58444398d622fe21ccc0af1c59085630895148297320403c814b042a319c1cc8439168a3a2c15f8e0d17b910e60a5821518ce01e41cc867b0b1e4f349644399878e0f3460694d515d508560a58079042a0e6431a8b670b1e10e4369884e87c31d543ab81870dc508560a580790daa17dc93181f5042a175433d83eb07c255943d442158baa0ad40ef81011616312c10a9263184d07d61ee882503e6168c0a28796829f053c0fa46d5829601e405685ad07d6043c06986d5078219ec15f874d17e51b561f58bff01c232321f0cb0b07c22b7a0a5c14b18c903360ef80cc8d9f08bc0b546a781a60e3a280c7310a01052e03c83990d9e1a9c0a58b648da747f4aaf8b5c8d4f496c3538b088d9f1cc483682e717690e66398906d05c21abc9db8bf2819b16b41df83eb117e407c3ea86991ad6033210ac5ad077e0dbc36783bf07d617ec1b782f10faa033410a8398819b16b41df859107d622fcafc858d0ef61f4c066811b2406001410046a78baa0a142d68c8b077e1a6480f92332ac9197e34d82e1228518d607785a28bab09340c1897707021752316c47f228917fe04b802e8bef389c3478733176a0b9c8a0414b880603bc0a545d581da03a4656802e8b4702b40874147828e0554017459f8b3e4894a608501a986213467844fb82de4d8a276cc8b0ed22ff2272c3812ad1134e0918c8a88f7151c9cf4217842a085c3e44431878e4b22204c5970e4e17521f9c58f25910e3e254863487171a6c96440e18d3612a40709416860316ac1f942df85be19dc1b687a885bf08b4919899f1a8e10c20d7cd170ef20fac3e78cd482c3163c0d741238b2219fc0678d1728be12d203cca950246058403c4263886e3ffa0b0c26309761c9cac081611511098e54482631dee0e3a131c7272909058651c8a5b0ed22a3a03cc07914fa29243518a8e813f16448bd4079951201e4091840923de027c528830102c221b44cc416194a21a6c25f8500813f47bc04f816114b60b7c8fa87e704c50b7e4ce82df1441098e1df898c813f0c0425f86af12a629541708ea080f347bc5448123081218b42ff862d0602171c2e780790906123c14283df0e021984b01809f16fa100c07888b3246e345436a8842813f139434286a928ae0f7c04f82d125aa51d427d409f84c64a8203cc3010b8e0a141ef87012c0601e45be840301e222cc105812b055e0b5c68a80ab045e1b5413b8251108501e6180862d00f2034c53e8a25134217dc3b1407987be48dc38786850b9e171c14285970e02240c03c865b08f634a4168825109a6168a03cd60309da01e404f9233071609ea32dc52b0a5e135c42e94f28c5b0c0425f807287530f7c343861d0e3d0c061d486af0c5a0c048334639a2e246d423a8f308c5b50e453e43a9875212f42e785ffa0be17de53e82eb134112f62cb84c526690ea62cb83a90b8a173c25e4539a5320cf4ad844bd850a0f7c38092370552580c08a81190d0a03a40768049119600ba1d4d46707be0a1466985970e0217dc2f884bd0c9a191c325945705a20b3c07683a909f613b60d085af119512f62fb84ed0eb60f7c1428cd3246e0aa40338539246608bc32881670bfe246425e838b1996141c54045ff92e210a43cb45f789da0f7c1428cd309ca1a1403386a90b470aa429cc22d28ae059c48c8ccb152513b61ef828519a613b227dc28507be48dc15492330e1e09bc13684bd12323b2483d906f19323b52276c4e50e1e10f2269c70f09a6210a272c3df246d10a614283ff115d102620486af0602432a204c123081210a2270cd1f20ad10262cb8549081110ee25f90ac885310a426290ac8853165c14283df0e3a1a1438d8cd3212210a4270843b0b8642b2270ca83086e2a4a21dcd970e022034279893f095a03a44b844298b2e10262d785d2858f3c5c6fd8be2856719449a182d082c3058452893a11325058617082e31331048e54a8a8902462a64159868f02c23bdc33d82c682c33bdc2048a15079649fc42791fd02c2285c9338a2082c30feca338a1329f60582204c67b0c12366c68580cd109e216490191fd0e924f742048a3d24ce2912204c88f02020ad4a338a292aaa32cca5a84e0858f3dac16380c9018e28521c7ca5b14921eb451242c7931a033c4c842b395123bdc54c82b3058e218c204869b1342378c1c78a1301a633e2204c9931bc6285a163c86315320acc77b82c686031a6c68142c7858e285c9c0898c858f378c16342b3951247bc54c82b30602102450b8a1307ea1a6c67c8a2101a651fa204c609109e47f43fb840924ce2a3a204ca2b19f2295406985a9114d0c0654c82b323de04041638a170ed22882163c5ad0cf60f343048d0b057e213c42c80cd112a480c8fe87492aaa32cca5a84e127b90ace8f7946714720b1c51242a582360aca0d7c2d907ce2d32091c123035e2a5c53f91ef14961a8c54841af82460c040d78a7b14ee47bc1528a40835f06bc180c123081229ec53b91ef148249fc427885723fa20e48f78a41106e28c4a338a51060229e2204c12308122a1c8f78a430d462a12204c3eb0b1e19ecb04898505c2102446e83eb0b1e58241e08dad109e19ec4c282e123fa557c42d87d9081a0db4214843b23de) (ReplayFast.packedGroup 6 0x481c385922b04b505c6583812102e2169c2dd83c9102a480ca8391e301a605bc4758429189905c600794d318d104862768121155a04842768b69024213b40b6cd9b16ad04860908b0d0d7e2c0a090c00f0242534c6348c85019e06bc2508c4c82432c1c007812109f6318c1f4810b02e2311c1bd83648243366c1e485a703be14d4182800f034605b42ae84fb0c1a315c1f4810b23c61e24206820100be0db409080ad07151836348853501ae003ca9783870b0b02cc0eb41218792487465186d9052a048206bc60d160e003c307858507f617dc06b460f8c1a2c1c307863393562c0a307c00f02021834a86849f160e54043bc8c5f07f617dc1e494fb09d518362768b190bff2ab4a868b5e8bef09346b745e5828228222d9c1412aaa00146594585957a127c5cd456989f62e6a2a0c5850b0e2afa06bcb9107de035c5d644ff89da2c6227dd4d3001d13e627694d3168d03f607e8e411629035e06b8912828f0bdc0c68147062b079c18a40a98a9a02a40ea44ed8806544c0074307860e27e2275cb9113ee543462044d39356323a163cf17058e37ec48e8de88357069c0d544ab9fea06c477444398792161c0f6442986f255a2102c6610cc60812176d34305d910462088169037110460dc84f9023a2d5a202c0a10bfd100693c866c82db0f340b643f59162317a1f6c5870b022aa2090c1210f910eb643092668717213c42c92030e9207fc27d93dc85bf19f41e5838a854b0b8416e8b1283732f1400782a5070a0f3c16f8585023a2ca42d383ad29aa06e456743ad96ee0eb45bb83cb0e0e48942b1856117da1a0c255884f110e14d467442a5823a2ca45ef800f05be0fb45bb83f529aa2b3c1e089210b4e16140d18bed09d6480cad585bd10421e0c15291e287eb535456783d70b4e16142ae863306da06e60dc8f3a87db003c16f94d5075b2b3c6cd8bec854b017c15281ec85bf003c08e8b2918020b5416f431d86f6064437e83670cb214ba16fcacf0b0e1e02125c2e7155d047608e824b001e2f14a178bde858717cca55424b875a003c18e92e307da2e141fa82df04960b0c60d43ed87ea2dfc16f8c1485870f5491f424184820b0a1f0d50d18150eb618e811d181d0e461e58b8486d709ec01e92ca86774b849ad4339901a05641eb838706710b7e16e82de863b003c08e831d066b161c43c431da85e535457642fb8f622b9a08ec2fb023a2f120a2c39119fe20940a2856507c10bee08e8c1f0c1a306216fc5a50d3619fc41a411d823a0bec0ad800f0e32062c0a180a102aa14d456781cf06da1d9a097c72315fd047617d811d24b61694007888b128a219c3fa85b70a6a050a08ec11d05f6003c18e94d5025e2c0c3068afa825f0f5c1f382df025d0c76647860d1909047600794d5001e56f408e8bad0c1a2e920a1c71902aa0c7208ec45d0fa647f414082d907ce1c8c44486a10d4a2c0c3e991fd1b1616943ea8737034607742c3841122f635ac3e4803b023a1b24647944d130a157430781430ed6179218ec719031602840e842fb880e227213fcbb10a6e2e7212dc5b51c5109562c387ea847f151c683423b8a8e348211cc3e90b26582206ec0dd00be178a111c19b1e5d06f61ce836a833725ec31c40e1a1623b840d98fec81b33fac7ed81ad1d710296027844c813700546574033814a026c017402389a60f7c01980d903c6038414288df01de100c17d802281c3036401984d301c206f4ac040e180661cc440684d301b2496c07081a3047239340cd83f5044508e60f183df05ee10041bc8e791a5e086c12a86b284471b54632419b97ba2b345fc8e0b11ed036601984d30e02066c06c82852a960fec2b440d981b2038462485f716c906f61c1885e8337134c019926316ca134c01992c301c2068c269803301b21cc492d8405101a1b9c726822d060a0a44380867700fe41b483f904703361c5418e894711663fd402082230f221e643ce87e1037a406c00b8451212208e485f827104ce1e3c77490571236432a11cc7db216e0d0c28d41bd82e606940d48c3115be31141df81bc8337068c4068e4d045a0f7c38d90cf0afe066c19d8ff5075a3a0484884e9087231920cdc1a3026225b480d817318621dec56f40d9806647dc398803309a6365c37382f707be1c041168379066a1b942a083a7121609549d5864904e900ce26980d900660a140f188df01de023c5a8924d12e24a4a019cc2501c200ccab0823901b20fec269828524b62c2462482f119022d942c8930b2b4500ce269823901b20fec142897101da580c1ef8429006608ec12d933f16c9036661284ff09a608e492d80e107be1c04ab084ed03c60ff4ac085b31c3a082c06980e702de066c11780a3055a0aa408c86871a2a09fc26080d90cc209dc11f83ed03ba0f14ab7872505e21f12392cc39071e30fa1f6cadf15f22b3458083ed071d13fe269823907be1eca276cc8109da2d9211cc23901c2068c49584d307be25c407480ed2c0610a4577802e817f15f468a80be85e70d0c2be423998ca03846408c2517fa0f9c170925b0e7a2c22103c59109fd052e0eb832b03a104be15682af04720e9c14382f30416081c2b580eb028e04ba070c4d307be052c03c94e1029601e467684d307be4f546248c8117fa2d9464583f101c11c66a8a82f90ea91b5658488f7192119c6338955a8da7))) (q (q (ReplayFast.packedGroup 6 0x2d0ca8689c08283087c5f0411b96262d0468b8737102e1d7c5a1411184b62ab4119917a81972cc43af8b32819316f440b88210fb21cdc8bd91e503ba0322028c5a70b0e16ec02880ca816f050408885a7016e046c5c985db19c1046e2d384b318ad032e40a92032aaa205c39b8587079210e4afd80cb023605b690181df07ee085c2d94141816e2bb2088c255016f050405b816d06660efc2c385a70b6a0a5440a88171042480c39b87d923c64794aa1816f02210a5667091e7173d05b62d3805f052a2adc558816d19c10a562d392bd0fae1fd4149cce115f509fea5a8b02828307540f68027028104461b6813108561304088425b8b0e160c552416d87760fa440a882124061f648f185fb02da103a0f6c027163102de05b8c63016e09544ad81ed00be169c0f48c0e84ab009c5a3424b8372087c60541ed95da02de0f6824b0b0e095412d80b71752479c162881510422dcc90187d923c617ec0b784e5171902de2c395390e6e205c05b425b83da0ccc125425580be0ccc5c2424b957a07b4125825504b62bfc57b91e684b7092c12a858123ce2c0a12ac3e9102a208490187d923c617ec3c4816d82de05b2125c05f15aa2ac41738581077a58aa119c737102e23120f6c02703da0fb40ea896323ce2d7a0f7c2a506c107b602f8b3683ab009c556416d82da13941894189823616ca0c3c16b03ca4e620c1cf99029f498421f40118022314204fd50b0b0e27bc4f680cf2a12027a064c3c307d60d141498d58804f053c01385b501925304190872f1bd503260a785b5098e03248f48f668193060c0a785b5098e2af41748afb01923e1a0c1c14f136e053c4ed814f140a16d426380cf0cfe3e6467d92910a623e6a0c0d155053a442a0a7c0270143545407580e7043a062c2a3861309a20852013ce0d0142009c0c18bfb0f62321a013c0a1004e2832050c0271c1a04740508ced0b6a1cb402f86930302053c2c0818718d1028692d80a0830f0b945dc4181941227ac3bb8a10829f1b848674027804e028209fc05f0b6a1402099c9e316a203bc2b0856d030e0604248814f005d047e02f8b84814304cc09f8ced023e02840c481d4823f062c676813f026602840ea858700be09545c08ba923ce253441086f70fb217ec08f8b8c83ab2e5ca868c5a831309540c1cb730ab62ea2050c1330142283209fcb05026702842c08133027e060ca9c8737102e33b48f38c5e8307017c67689ed07c22dea09fc1330b0204fc08e88992a7104fe09980a1027e06242c0894d0dee047a09fc581030604fc3bd836f09d5060e1f5858100be060c4bf8b848307017c4fa413382663834050818319da07520c1cced135d04ce70683eb023a0eec20385810142169409782db201504be4d389b30e4626a208fc38129e90286a8c812f1c1a04cc67681dd023a02845ed818318b5028608e80a106de07b2050c5a52a260f8c1d2818b2a2a161c3bd811f026214d4a7180a103a107b65c68bcf0e4630f2097ce0d02662aec5658ced025e2ba2099ce0d023a07b4a9c83c50ef21cdc8fe87d5102e07bc676813283df1604a8983e303165454206836d0b4a52e45e186f70a6a23940eb80a181421d520f6cced1c1a54540698acf03da2b942a28ae683db383455e8b030e462b3a0f4d5092a71075655a82fb158904ce706951903d207740f68133172a07545b7413391a607c43bc91fd1112235c616813317b107b66288c2b17262f5c369926683d3383408e41d588fa15120c6c72928c9060e1d68b970b7e30ba0b6c2e10495035e445955f1591017e182841101ae003c02f84ed13922ab40c1818d01ae13b40b68b68831b063402f880d080e21aa0d7c3f1071d063600780d709f1060e06b84fe82fb02b4a984171870e0bdc1268183031a08cc01780e91b55035e00780d7015a0e1c02f89c90b4e05642a3893302e207540b7817d07d2478c90187d32c1a15043a5417d801e534c02f89c9126605f42d3895f0b7905f62d38815102e480c90391e303fe0fbc61a8ad9245e2e2206bc0d70b6a1ca402f800f2b0e1dd206bc00f00be035c190886b1019035e2d380d7001e017c40a83870dd2056419b8ca5074a1dfa090c5871579035e4a285bc815307640e785352b99017e00794d509da048458c8121157a048402f827f01ae0f6c380800f05f205f417b837b031a051c18a8191015200ba0bec58702422e440d781e9016f479c5d6405f82422af409081af0b4e161c2dd88170e6e47948bd803b2a0e02dc40a920323c6046c02f800f034607a40be876f121a1ce20f4c3bf11d506be2b48121824206bc09084ed16ae345c2d287bc835f13b45564141833a2d5a090c12102821a8c5814141866604860908587001e534c0a08c5e82e30ffc2fb4121801e534c57640d7824213fc0908abd02422ec458380d7024205c42b481af0b4e3cec1e68737240e4bcc0f641af87d20f342d381df0b76541ca82881700be1cdc6b581ef016e178a0b8cbb9024313b40b88aad02e2048458384ed035e096c5b181e9102e0d3443b41e987921cdc90395fb0e160a7c0f4425b801e534c0b884ed168d06be0b884ed16d105c60908b07001e05c458694d315da169c2dd8817240e0f2c38588152406077c1f493292a0e0c0c8f1829501a605bc3e4842906822b820b8c121001e05c4a698b070792169c2dd88170e6e) (ReplayFast.packedGroup 6 0x3e6326836680bf2234a72802e807701dc087400587aa1eca001c5e322f6000c002402783160742008c009002251ec2d2800900220ad40138587020216f440a88171042480c8fe87370fb2017ca5a8e8900765544aa28c5e807755542c38c33127a45ec8f2803b0311017e01385870c6a2d1c3058b5e80a3166c28687110a110046013801100a20cd42c387811651014697180088023009c2c381010022014443c81b880a316942c385bd102e1cdc40a83c500a220ccb02803b026a017a028cb470ec22ca2008d5190022009c2c385a50b7a205441091fd0fb2083c2fd82b6804f03e4028802681f304cc09f8009004e496c14283fb01f2169c3bf8815052504fe92d880102a62b3a099c009004e03e492d8afb24b616d45678b030266151207cd25b04322ab2013c009004e051467f94d503ea496c2bf80f9027e169c1258c570f720504630413f965a2d245a085a50f7103e6013800919fe15fc07c85b52b5604ce069813281f3009c0048cff0afe496c0fa94d5028a04fc1dd8b5716520f9c170870901f20dda09fc1b916720d54598402795da04fc01389450b4e0eec0a381690e122b443dc8ac682d3051c2d380092b5616f406988210fb217ec4bb8ae30f722b6a0a3c5a70776051c30587611591051e00485a72b5616f4069882112e21f642fd86c4804f250c0b481470b4a009c67041698c162bd20a3c635155904fe09f8afb028e06e40a9c7691605051e56b9263001104fe0088aac8267043c8b38114804f1694013412186f6051a08fc3ff29e104768f78298823714d40cd41118266064a07ec2eb0ec5035e3a092ea811f078c04740b78e023452054c1e5119501062d4864080530704382401d80820072013c81523fa035c6a48ac4802318d408e4009801200440138321024200a401384ce80bf21e40b6402983da009e02f80270b4e542c01485870bc901d6243903e80bf0024014802700220c844db9213160500a600485b5031a02b400483890022017c1ea859b0f664bd403a8cef0a8e13440ec8dc70a11009e014800900220c8401385a5138e542c55640298012004402f85b528ca0e2401485530b82055c394895107aa166c1fc83fb015201d2014c0ad00120e24008802700be16d44a883f907f62fbc03a8cef0052151c44b4075815a09f4139864d251a01d408740a99b8e566c38f401180222ec405b80fd0152169c0ef8011022216045dc8ba51a1a19ec42788570fe612c45d641118e8a2ee205bd25b016d03f6008811e816f0044054811f0b4e16040f48011157902a60138b190023004405b80a92426321a05bc0a9016d00460088a0d0153009c02f8581022203f4054811b027e3434427885923fa1fd40a985a70b79054e00483d3004e537c59f83f1111253840dd413f8b02134c5b4411b98522cdc2d386071831044692d80fd8152160407e85a72a1618ca07ec0a9004e17fa054c011004e271c2c085e480230024008925b00a100a65a58169164100460048389022200a4008853507ee02b42c385a70152075c098816f2c1e10e2014cb05022203f400880090b0214dc014811b027e54e4ac68737102e479c647413f8b4e2c34667884f24060e24057839902de064457083ef0406043a08dc94115e500a60088537022203f4004811b00520e241cc95390ef204be9018690805303f408880110a6e046c00483d50b4e077c1c483c325ea0e64567819100520bc4570411b8b022bcca9c8737102e479c6374111804e2d8c08881d501fa009c5b4870d16ad04460138b6300120f540ea81dd01fa00440138537169e0e242d283c325ea0e64594819100520bc459f40fd80be009c59b8af70bb10046004801100a316d40c64011a4b600442d3810115ee01442db881523fa09fa008d25b004e017c59b80fd0b4a160c5568b632a1e07c2004c009173600440048027168e046c92d85a70c0e31a2004c12f001204445d2805f265e169cb008bb8825f07b4004c0090236160c1c940098012046c2c1802705ca271a065c191243d002608d805f022200242d380cb0c0e160c1de85a7025e04fc45e9542827f02b41de836d06de075c62685352a0e4ca406982d909ca3002097c16f032216341b78c4c8197169c3038c288013044400881010236009c0d1805f01962da493f885910b61fd43ec875f0bf604bc0a98693015a2d6c44888d1202e3b940008771001104be0c88b3a81972ce493f88590fea032a08dc01102a6017c08885b50d26306463e89590dc23212088c011298204fa07ec02716ad03269098c5e813f307c6868c868023009c04f80c90236161c00880d307ee244a064caed013f027c00880c901a6161cad540c9813e07b40138111019e2d5a05bc02716c5027e00881d50b4e034c1f4820124061f4c04f80b7155e22c455c40b788ba2b3a04fc0d3157a169c1f482010f1a219c90187d300be0ef456b85fb15c2535c34a85ec8023009c05b809f0b4a03242c3821f0b7a205c39b830704aa0042064c9af15422b9c57285831355027e01380b7025e03242d3849f013e08cc4ed409f80be027c4e540c98b0e0d3406480fd2a1245ea064c34d0b0e017c4df80c9137504be12d812f052a2bd43f68ab8852b250c4d5412f87d2017cb03812f059226cc4d8875f11d6141442a89ac84b7269454d825b05c909562c389aa8467161c064421f9626)) (q (ReplayFast.packedGroup 6 0x54641f581fb179e2f345e5933709a20e5c2d4838f097e2b8405080d3040e2f5410680ed177507eea33837307d607ec1048bf1159608648f78b728413519c1cb8ace83f7519c0fd82090fa61f548fe873726222fc412d8751040e14945fb864f1781056e0a1946714b6056c21594672a320fac21f837311ee2b3a21fcbcd02be2b0a0adc42b2a32519c8f7815b24b610fc1b98375177510fe1f5843f179a08645b6443f887e0dc45e0821916d510fe5fb821916f1096621b82588873519c5fa442ba8ce2f7a0a1c14328ce10ac90c8bd28857519c5fa830387e21a9ca8a415f82be50320a1d46717d902860a18861240e0ebc43487d907821d84050414387d6527c18140a1aa32519c5e5820900f2152c050814317d233345df4303a8ce0f0463c82bf17e90bee17d8023060510a6011868f0e5e0f24863442782da2eca208c6c11945040e7708f6b02063eca0d8c42f1d8e06c47ed43c396d219ec5ab4377956e19f457e42d98ce62c5433e8b5885ab274c67983770cfe0c0a129cd23193e069469e41cfab2a496c77b872882c3042c183411185ee05441ec8cfd05aa4f3ca4c819106ce09840e7410b83460f0c1b6814506ea062409e814704a605141ba8189027a051c011813f03460f0c0dd8111026a1cb41f5810b23fa05840a982d920d9058634081d50dee2422088c1110372008c09f81450bba0582088c023027e05140888161871605840a94253804604fc17b8d2f07ae08b412986d7279e34b409a440f80461cca206c04f08a1102e84f8ee908d642421f7c67b05290fb633d83e90f510f9e1ce938c87c7090495881408013002471e43e180125612011c009004501e6004807882ff00240bf43db801211fa1e4c0091c4d0f0e0048e4c877b002451b43ad80122dd21d2c009164d0e660048bfe87270024641438b801232021bbc00914050dae004853e86cb00245e84361801230121aac00918710d360048c7a86930024555434580122d521a0c00916790cde0048b34866b00245a243338012319a191c00912610c560048b828627002460b430980123032183c00915290c0e00489d885ff00245c742fb80122eda172c00917550b6e0048ba2859300245cc42c58012323215bc00916010a660048c3e852b00245f5428380122b32120c00917b908d60048b5c8463002460e41d58012322a0dec00916cd067e66e9252833356b490b40ed8dd20142055c55503ad017625185cf094900a6a2b81bd00520664076897728ae08c412680ab04fe11941e8839d033e09ac39582b500ba1e5c2638549217e3fd485b84e11dd1067e1ff833f262a0d8c293872b213e32ac82b4199a8ae08c41268029015609fc1ee83d1073a0a149198241093a0ab413693150e560752076d457049a00a4055827f07ba0e74142923301da0904156826d262a064437a40ed92ee515c13f824d005202ac118819907ba0f4414292330f36058c96a810d097e03b439982a7033d066607780f10332131a118d45704fe0f4439590ac815708bc05580ec83ab064400480790dea12ac83f419fa17e41b435d90c68053515c15b94572b32515c13f802912ee50ac1ce80d3049a0ab494e819f0baa0e0443e931506d632c492f8b4b240231aa0cfc2ad253a515c01481d5050a25dc118811912ee0a14a2b827f00520754156929d046203a41ce824d04d6067c98a423187fe08c49fa80b4846350ac497925f2b6e27f20ead457045e06f6acc82ac8053515c4bb824d098a0434014822f01db0a0c156402992ee515c26285d5021a03b407784c104fe0f741d19603050a48cc47c824d0f2e0b1414c827704f608c494e81d5037a00a40968295046a4ef434942358a1e08d214ac2950b861724279851083ab4c5c02e8167025216540ea8508858b515c15bc64719ca199214cc97728ae23e412684652856130426285d5021a09dc117929d0f2e0b1c14a85c30b92135427984f50a210a560b3805c846b548411a42938e564ed43944283a45a186c13b427f850a55f491b42598cfe1a3c8b942418c3648b209ec00904b104d60048b0881bf33ac14e829f1ee50346254855f291502e62c983c12a8a57e42fa87a90fa61f5436d86df0cf219ec3d782170e6e4f7409a813d06121f2405c80d10eb21cd4141882301be0b8434b824081bb03740ff425b97ce519c5a9411f8c8e047a12ac67d0d1e4502125c239033a306a119d58d1761088e3558c1e843f02b40eb42038b5a36da0f8d25b03e2080a04fc3e9081e1f4c3ea9203240e462c04f8c8e8433527c43487d90815083e1758348840737ac396805f0e62167a100c0090e05046e111811b2bba18e20f6c5ad064502760048c7480bf07b41ee94e123de02740f682ff19da4ab426e83a500bd02760f682ff19da4ab41d2809d00bf080402f409d83da1534676809d01f6130cadd8146840303ec43a41f18b3216bc2a5872b0ba507b68f7884683d3002431641e5801231220f0d58f115107562e1857c819303245a341bb80122ed20dcc00916c9066e0c48193801209645074189801230920b6c67d0cf62e820b4c0091d090246232809082a700245fe414d801232420a3c009141d05160048c648283002462e413f80123252007c69b001d00d634c8b028023484c60f400f8d322f62004c00f0012004401a4133884e05340f040d5a7c2213a05dc0d50175) (q (ReplayFast.packedGroup 6 0x1e0c42d8c290c1230620aec54b03a1055e28389252429049e141813e822305cc0f240e986f60442060c28b2a3e0304166924b249a19c2070c2b308c501f623f807880f70feca6d83d1050a4904154825f04fe0b3a029c05307f649ec029924123de0a141e8859507f6536c126807b039a150c2688cd30a161424195812724a221fa03dc595097e153c37883330ade15c41dc807b0a16049c4ab407b888a111c407807d0a19014e99b805305160a341da83b30b2a005c2e384ad09a215f2029c01707f6536ca33824d00a64cdc25f85cf0b8e0734070807927d201ec06c810d059a0994993407b8b2a482c10c82c32aee01ea070c0170b9e0e244b0405387f652842ca83fb049a014c07080d329b61a3c074804d0fbe2e945d681af172103a69f4859507f6014c07080e9000e005ca6d87970252055c08c84bf0b9e171c0e6857d095a17e42f486ef08a1055e2ca805301c2043499b40e1800e3bdc00b83fb059a0b4c08a810f04a24fa42e380a30d52058c094952a80a705240ab87970b45005e210838908760fec20f839f0842101400b8265021a0b3200bc3fb083e0e7c12694f9080a1034a4994db002e0f0c1d183a1083a108493b946700a60684a3180250d26043c07085df06a50386a31826702ba0d9444b868f00f20cb40708e9d02d9014ea4983fb29b6101434780790786107c1cf842101b217242e182c904ce014c16782cd0f2e23e436342c987860b22206d29725310b2606c82c9081a10fa029c01707f60f0c20f839f0842099c02982cc881b1aec2f7440582320fec21083c3292649dc135946307f601e420e94db0d1e3fa43ef84291709005e00b80b10809005e00b94630895005ea31824d07f6028c08c83c328ce005c03c949329b61a3c087841d19de49dc04287ff286e4d0c22e840d06a5117621f80d8881b1034238900f034a3f9a228c0a50a110f0e1fd9277083a518c0b34353865a3fd2126c76d08ba11441fd94db049a1bdc1e18353161a0f1c65f8861240e36b457d435387860fec12686f708fa32fc43087f1090e49041a9933e890f11441fd94db1772321433f80cf0b2212d4647447d8786093437b847d10c232fa23ec45d0e6e481c390922f0c1201e49a28ba487871db42289467049a1bdc556847d07f61144a6d946716d20f0c651447da8ce213c8fe847c88ff059c539447da4862d7a22ed1f708ba1db456b445d88a2519c8fb8b37049a1bdc8fb845107f6536c23e91f708ba0a145c2445d849a11741a983fb059a034c37b8d3688bb11441fd94db28ce093437b91f7248211745c286f708fb32fc97e8c2888bb2ce4588922f109e47f49218b3288a307eca24443f8b9e42fa1f9c59700450e461e3839086c71c1c60f831718321a641f9424d86fa0ffc97a839d049a0d8a21cc04f0ca910ae31f939682db05b46394429826e04ec582404f887a013c905440d9e9a1ad47a843ad88924aa44884395974a32146d38afa86cb172428d42dba28e45342358f10856f0e544fd42838046051a108c72f031b0f84357818c81df084401180ef01db0f8407640ef850606ec20180ef11da0a14925924d19ee122440582ac85070a442148211804604fc14183fd04210a0e46e87070e52073cac082db056e2af414185a90cfa367a16dd581079a0d9417283ad0b520afc16d43658d5e0f840ea922f109e47f41b282dd22850d969888364815f02bc202c4bf02310fd635880cc81b71a6ca6c8e972902036c43043b1968e0fd45ef40ed8d5e03b21cbd0bb1dc6122c84d43338ac64f92179c59707510b2680a8ee1034a3fb2151c2a32086185481d42a38c32185c84642978b5a0afa12dc625081906a6429929c81b303640d481a50366404a0d4cedd03523b1a122c67b1e461822120c629092d08ee1d982f2846f239ca74422182b208ea10cc4d10342005c94580a90a1617a422642158952343a104c5af0a96195a0adc15b05920b841d641fb80461ca20cac33305c20e620c6d14302b60eb432f82c882b70b74173824081db1cbc86540eba35a1aec8d440e780460632019c0332c2e3c12019cdfd08ea11bc88940278f16009c89184792249009e2378471226d006e019809d0036313a00cd51928ce0064a8a818b042a039c4ca856309b200bc97f8405004e01343ff93fd033e14ba019c09d01420b84a3386af0762419a00dccf901ce58940ca801b097e00cc08c401b99f2039c00d951901d62cbca3380ed07a2056c50e928d045e21ec3ff415b845e0ab20a1d2a9129503b61fe91f901da33b403c8cf901ce006c07580d3039e02840b3815b010a49ac029814304120b7405195f680a70434029826d0842173c539415b81da2cbca338cf901ce006ca8c80eb02b611242f38629251a1a3c11b40ed965e1a3c67c80d3014203b4122820882b72cbc3478ced00f2519c3578cf901ce006c06981cf0142059c0a181fb13a204342e7805326f6088429d815a83f7519c3578cf901ce006c59781cf2c4a02840fd89d084132eb42a28ba483f70434029822102b614ec9bd851f0bbd056e5828c9305462ec20a1cc6f15e631b45ce85a9052d03b6076859519f2039c07585b103c65464268857d095a22d42fc85f10dfe243a050d467014233e40698439028654645e94143835e2fb2076c5b10de10286a338bdf0286056c03c94670142150c5fd40a1a8ce) (ReplayFast.packedGroup 6 0x1b6011811500fa01e400c83f30b5e174cb01810d00f61c04993806d0146217c12f80770a520d641ae88b280fb02b400c4077847604b446340518046045400c83df097e339c012c04b0481007e0ec8a7300f1006603b8023022a47bc1f983df0e0216bc00c85cf0a96150c38e871b00f219dc342807f015203fc1b281ab286a059413282a9074e34fa00cc0230b5e01dc08a84bf07e60f7c380801909a2014411d829b19a6314c00b852924a60b1a00cc3f30046045425f83df075a16bc00b87010032009400f80a9125a17a42f888b50cca0b1a00cc0230b5e0fcc2e9801900ee008c8f783df00f201f45398165009a377438788ee8033008c2d783f30ba6045425f83df00ee47bc00c81d904ca217c0b540778046045425f801723de0fcc1ef870100ee1c7c38d86770d0a171c2e7807f01fe15f416483ad0252036400c81b103a2148c0c782c7021e09b413f8d08836309941c3816a81b312fc2e781290b8e005c8f7807901b20594155826505520e9c146820a81b3036400b4129825204b40d842c9804604541ef83f300ee1c7c34384bf08710aae193943284cb013413286028537008c08a83f307be1c04343862b0e3a0aac2e3823a80ef008c2d783f300460a6c03b87010476174c1ef870f055d0a6e0118115097e1c042b585730aee0a6c27b8d4c85370b2408a802300ee12fc14d42c98592045401186cd097e4d0c26882db0de506c60e881b085b70fcc1d488fa859304540118077097e005c374855906560e1c03c80d981b20a36291889680ef008c08a83f307be1c042e785c30e3a19dc342868700fe03fc27992c100ee1bcc1428329055103fe25680bd021d01de1f981150046173c66d85c3097e005c380828d074e0a1c11d8517021e082c07f807708150a361f983df022a008c2e7871d0cee01fc34285c30e020aa408783290da223cc2be407b87be0454011893b0516536c1d392df07f201ec3938b2f097e47bc154810f06520a3404d838900f2058ca3a80d90b86150c36895172ae214ca08ac023022a0fcc99a4115804604641f987010b5e15241648cc50d5e028cb01811501521364a9541158f2e0452164c0230b5e04641f983df0e020ea41378665014602642f882c885a702f408a42cd84de028c04c82c9855202a446342c382ce578c11d9232817f580c1f983df0e02009426a80be856f0adc16182e117890b0e5de8b2d18161da460442b786ea0ec2159c1ad179240ba14dc897002d0a5616d8016851b009400f80fe8517008c393842084ff08bc132d2a10135046e08d84a7002d098e85290a30d76417a120d33b048211320c9c3f30b2e064a12fc57309b21b8a122c04900e2097c116824484bf173c2a58844848b118c2f3804904d617c42f98071274a0384a2e9343048a4a7412f8262848b15942e688e719760454446824484c7287495f872a84bf0f7c02491ef04be1c3c37982af01ca339c09288c684bf16bc2e88049002e070c21e80a9098a02b40b2825f0b72335c5fd826317d9097e2dc898082db119494e816d04de00ca12ccb9b0e4e2ee2128ccdf002d092e70d824b1eee0a747c9424b85360a7c86f4245a4d60bb2111c2b713410866361801c842b24bc00b41a78946235400b40dd858e005a066c437002d027e93481f0813b41b435d90be80a716ac1f480dd1b6d006e1f588e10fa647f41ba85ad197e16340b786f701c9005e00b8c4f00362e743518c6e803731bc00b8c4f00a6280404e91ef15e6006c5a783eb11622f9404f873718da1a64066838f0a4a3a5c0d380d30b462a0a04fc8610f0e1f54a6b8cbf1966555445f869501a60d1c94083ff186d006e029801b1401014e00b8c4f00a62bcc1df87c118dd014e00b8c4f013a31b449391ef18ee20ec5ce4017813a005c04f8c77165e014c5a7409f802e027c5a781cf15e6378c636409f802e014e9098c6e802f0274500801b169e005c3938c77013e2f941fd807b00a609345ce8c71186e0f2c33e858b29f652c204fc09d002e1c9c63b8a0100362d3c4aa94d9013e2184579920723de2e7493f8c6c802f280400d8b4f013a005c5f28c6f0ed231b20d8c0d900f106ae21781ab036105b60b68e151c0d0686a0a95fc82db114c703846708da44620a1c58f0529039e0dd80a18142582c0d08ced01ce051c0a183fb02d9068667681b902a622c40ea416d83ca06240dc813507160f14aac81f68287039c0c941398b260912050c0e700bd027e2c982df01b5004604f80a113ea0944008889a8143027c128889b18520f6c05091ef07220d8a050c3db184630a456b80a1043229a40b381391fd1028625f8c1f1832304c33d84370429027e6148c230b160f6c47880a1113605b4534809f11c6306433d83af10ae21643f987490446068456b824b27ba152c5c284e709d2421405781428343166467f81a0844712fc60f852d182506865c28c1918464c7c2aa8c13100609620b6c8f10142226c1f48c291846162c1ed81a302da582411140a198320f6c0d0816d0142088e8f78b8481430f6c4788c291076238c11180a082db29a40b68ad684a3068453481cf15ae30a41e68c2328061de48fe9519180e4c4460f4219983e068444d8c291846162c10c8ad7079a306434c867b2591086601583da834338345e28ced183223c41118c28813f30a41e082eb013d05b661188f1281a))))) (q (q (q (ReplayFast.packedGroup 6 0x165406b85610ac629ccaae926b1c4214a437e835f1291064e11380e90b2a035c0c985610ac6097c24581970a520534a478aa32a7d08ce3d18118844f03a42a5819106f6097c0eb421d850e173414690a281d303a40c8837b043a4d0c60883670a3a075a10ec0e90326064406b85610ac614ac2a385a0829b15842b1821c81d303a40c991f70e5903a61bc88bb0326058419340d78b3a16640c991f701d2035c2ab82f7044e05343969180844f0f646a6873b2b6508769808528842b06ac09491a6822303bc08881b883ef079410a877903ee0e2a10ad1fd262207520edd11f225204cc78741d3a126420c09690a283833c140999116833f05940948efe833308dc07ac235025a06ac891405d87364dda027ced902523b5a01ec0e705c60b6c0e9838901ea00f42d7819f009e525413e82750bce196405380b308f6089a027c10101ce074c1c482db05c603d401e819f03320174130804e80bb0e24210877d24f2506c02e8214833f074c16d82e302021374a37804f81f61abc05d85b919ae3ed201ec101007a067c05980fb1d5d00f61c484dd260e3374333935704f600f4059804f089e4ea4135404f809e2e1c11e40f581ce0e24210872705c603d40068cdd296e1b2cabb93170b2a1344a1e864902b2561c185850a81eb039c0e982e302021bdc07a838909ba16bc210872703321a4cad69495045a18ac6e386ed0b82135c94c85288333243c99b927904f6052605984c481eb0e24210872709ba03d44879275266d03d634995ad03324a3405985c1066209ca027c2090b5e1654268804f270a467a027c4d128c6165410485af009e10549c292be809f16bc1048cdd07a248f420c93172416013c0e08149292203d422f843883a708cc07383fb071210641d183a105c6074c2ca83fb0b5e1374268857d043a02f406041d381ce08cc1fd8389084249049a894db247a101c17182db03a607640b780a72416076ca7687df157a09645c28b19061e1782119c0e707f60e249a8923d05d249042108407157a09641198b84864f1cb483f42e385c6152c05082e903750c068bc919d02663ce217ad0a30362420a176c04907cd0b8e2a5816885b7383416d82df85d60b8c5ef42db9c1a4b8c17182e916ed039e17482eb01cd089e227826a828308c414c836f0281039e0738144835b0b6c16f82ed206e0c043258665035a192c94c80132ba23bfc30e8f0d09c63c246728ea705422ec20d6c64b2532004cae8940b27fa005c88d90251f7e06b47c182270f260bd2180c2db05da0b7c769940b206e228c00b84db223640940d6836b100e4a6c1138f8285bf0b7c30f82db0c961992176c45705b50b7e781801722290b6e16d905d02ca04a477f861f05be4aa43ca869f0cca2874007890f09950b7e82e816505b640dc784816502523bfc753861f1a723c2c31e86650c9a3bd411380690f221e74967845b048d0b6e781816522410b56025844d059b179c231414d829a03341c542c981ee0d2c28942c78b325232012c393004a06f2161c3e306690aae1e49540854b058483f429b91ce5232135c26b212e42bc0949086851b420c0d590a0850f42dc84881ab217d09fe334806484d709ac0ab81ab210109ae84a812d21090996a46825f8ac6239ca2e8e20848b3ec47d681291f5509062d785d7264a1214941423b8b2a32f206cc5af0666125406c4237a23244940949136846b445c0ab91128417119422041ef88ca1162000c4650001005e23a8016836311dc00b41ab88e6005a043c087002d05b6238801682cb11bc00b415788da005a099c46b002d04b623480168253119c00b411588aa005a07fc479002d03662a58236817f19dc16a406d892601b204bc59d02650186030842a8067064caf74027802e00cc042802681130cdc0de83bd12ce0d2203ec2a503de2c7a03dc53b002d01de2d4823480db01e42a8808480a3022400b402586020b1200cc9fb06ea27d2007c3df0e02008c1f98115097e0064086800f08c616bc2f880a9004a174c1228077055100960118115097e006400784630bce17ccb0183f307be1c042e785190a861c6c1a192330de5003e00c80ad07be0fcc08a8023001e173c38d85c3003247bc38080510a060092028c023001e150c38083df07e6008c08a8019001e173c38d871d0d0a01b4028836d198101462e184bf01520b3402892df00ef0a1c017c0a3013200ba036c70107be0fcc01181150032003c2e185cf0e361c7434282cd0d0e043403682850552098498682d080db003c01181150b9e42fc3578881219501460ab8016804b011c161400f8032003c0238115021a008c8f783f30e0216bc01282c3008e025c0df825f0a550096011811500320fcc2d785d307be12fc0128ca9087a02fc48b400f8046045400c83df097e0094086807b002e014403e807900da01dc06c80ff0d5e003c85940778a76318a036c023022a006402883df097e043400b807700da237496883a705522fec170816c80db008c08a801907e616bc1ef810d0e0203fc03680a3013209ac12f823b055103fe03e8023022a00641f985af021a0f7c38080fe80ef008c08a807d00f200641f985af07be12fc012810d002e1c0429d80d900ee03fe4b892370cb64e3c34280a881b3005c96883a7055209bc4f940778046045400c807d00f212fc00b853b07be0094036827113e5) (ReplayFast.packedGroup 6 0x849fe81ad0c4214741c393131f763e947ec829d120d0156074802100b24ff40d6826704e2188430d861d0cc6179c3028eb31d623ad475b80451c221e443cc879d0fc24a6402d8055088618bc9a584e31d5a0e1c03a40e980b206b430f861b0bd2422435b9373211500de01b8d2719710166074861f00b24202074c61f04e2016476b828d0cc60594074861f004201643fc81ad0d6e198c30f862100b2066c99190dc83370a7467281ba81d30164138861f1dae420430d861f00b2422402c86210c3e40ec30f81ad00b203a401b8cb90f221e74689891b056a4c4c8c740e984ce412a02cc66300b204cc133904d0cc6016409981ad0c42066c1bb909b01d247c448d419b8c36198c143805881d3384481e408b80b6110a02cc27100b23b62043c0210cc618140454059810e016413882671da1022e2ab84db09920cc422140878f2206b413886210c3618140438e1127ee3aaa043c2711d9d0166331862104e206b4034812900b21e74689934b056a4c4c7788075808a00840d682710c36198c30293131e7e3d240e58e110f321f8402d844309b6155c2e78f5080b306b413382710c42186c30e866300ea010c02c83431e563bf47a58cb925da1e443ce8d1326960ad49898f4e80eb3afc75e8ebb1d8601a40228cb90f221e74689934b056a4c4c762405980ea13a401081ad04e2188430d86631dda3c9c188829d00b208aa03ac4e9008606b413382710c42181402d84430fba1f8c3ce87430ea63bac0348d1326960ad49898ef080b7198c010805986621312010c1ad04ce09c4310861f0c36198c81f82330042090c65c87910f3a0d44331861f04e2099c0d68621207e07ec04380210c3a0c3c119861b048632e43c8879d00b21e643f08133200213a4317824700b6039c15940599e2a43d48b1891b1a2609fc8ba402183f6188481f81ad04ce09c430f861b0c0a147c01091731e2a43d4817829d0bfa14748bc402183f6114c04385350c4240fc30d861d033601648e480e90042401a02cc26703f6147c0cd8059010e1884138861f046640fc0d6861d0cc6181465c829d0f320da43f082e30116016c221851d00ea13a41b540759ff23f742fe900880b70cc403a814680b3016c02c902085c70b8c159c05100f1066e0fd80870c4209c481f81ad0c3618747998f371d820a7418884e904560cc403a819a83f71884138861f046640fc0d682670c36187433185eb0c0a07ec159835306023ccc7978cb909c61e643f08443066201d40a386b71e6a50acadd4301856607ec00b90f9236e32e43c8879d123646e4a158fcf063e346419f864310ba46f2159c1fb22de45cc78a90f519720a743c887990f3a0da448d917528563f3468c94430c8601ec8bc8527056507ee0fd916f1e2a05948b141fb83f6005c099919283f73c840948f2e810f072c0fd8086848f188481f81ad04e2187c11986630c36090c65c87990fc2181403a8442810f188481f81ad04e2187c11986630c36090c65c87910f3a021c03c424386b245ca043c1ad04ce09c430f866306a2198c138861f035a099c043839f12360c9c98982b5048e090c321833f07260c021cfd0f5026643da1c9c5eb12362174193c32722e90d4678a8f211df20b3c689827f856a4c4a0fdc66303f6198c0e68d790cc617a42f3835083f7072c27e85570b9642b20d6c1ad20bd008627481a5004106b60fd82710c42198c0d6906083f7198c0fd838726264ff471a827f071f0f848a14387a7fa099c99182d083f7198c30f827103f6173c0ed43778cc64c8a0fdc2710c3e198c26481fb03b507060e0912284ff22e428f82670c3618743318605225e44cc813851d226a4c8c874897504fe44c21bac2df13f60b844f5436b834a40ca1a9cf37002e46ea1a8d29906a2146203ac66304e2099c1988ce500e90b3e1678f211df24f8c79a42cf82660c9c48d90f680eb1884262903f019a187c30d861d0bce01d4257835319e6125c1cd839f24963e1c167831886a7131406689d306a60d7414e83659e0604cc890435d887a109a1a9c33d2b7501d68978f3306b20cf421e8fd1020e01d44eb433186ba198c138861b06620d64257835286630d7433182710bce0cc21b1c5cd0e9d0d76138835d06bf4ff4087435d8cc6033413382710c3e186c30e828d0cfe0d7c011800f19e6125c1ae843d172e0e6c1cf924b004e0b841678b7286bf0a3433d86630c3e18741af843d11550d7e33184c0851b09c430f861b0cc60a321aec0230b9e1c5a1acd19702663cca1a9cea902663e421a4cedb0266424a1a1d0e102663bca198c33d022d0cb60e985cf04d50cae2d58ca30f0a4aca194c13323550c9e0999198861f466c79b813322ed0c2e8bf916b02ca3c7217ad2a905d31c3ca2842db85b60ba40ab816d1e790ba679380ff23410b6e7a191cd02ca469a146cee121120a1e099909884c304cc84f425f9e9a46c4099918c84b3096479e8f1b03563d0a12cc25922fa03fc8c142598362005c8e6423d9cca51e211bc2371e4e3cf40948f1a846f08dc8be816522d108de00b8133234108d610a9182846740fc7bc80451e29065e55e867f06ed064e17a8eda81d346dc8cb851f2061035e074819301d2165406b83792ba5064e2e585c92159044e074859501ae11243d195d30466179c08781130299035e074821d06f2064c074822700f2)) (q (ReplayFast.packedGroup 6 0x18c07187e903dd041eab1802104e903de2cb948c81d3152c13240cf940e26e406789dc81bf44a4096911e819b0fdc1f5833480cb1c9c0f84005800a05fa030c0610b9e019204ad18706523d1a048c3cf070647e411695e9102651c2045cef7028d010e021882d105e49c494d8369041608a409d809080fb05940ab81291da6418c680905a80d301a424e932280eb00843324069919202c484490b9025a4262032d173237e04b48cb406180c2085411a815722d101868be91cd025a468202ed18f236604cc7a8405ba11204a484c404f936e271c50289fb07da284201cd1f90e55008601c861f0cc600849a182690692420a022c3271e6900863108039207e008430f861b0c3a198c2f3804f22aa45cc8e490fb008a50243c8879d00b6118c19e8fd12496018202dc0210072186c02791550c3a4724310903f0c3e45cc02294090f221e7487d8663232e01a4689807d2696016a027d24b00ea188401c903f0042187c30e86630bce18140278463067a502c119805d00ca022c0308fc71fa61edc7d1408ba1de43fc77c90fd2042005c87c851d220218ec1a386f880c3018479a915725ee005c8e5851d2371019687a917500c23f3202ec79f253608a402e879f253608a4045915921de3c448ab8fc7205a005c33482c100ca454c28e915a81170c34854404f8c4240fc010861f0c361874045879f2536013c88a408b8042187c331807c810f0e7c77c407da21644548749121025201a4408912b012a409c290913480eb181430e861b0c3e008401c8621207e0a7403a87910f3a179c331827308c6492c3b986b72332344c87e4075809e089402ed61f228d016e15a9313238d01561b29114809f011412b8181281244cc14e91c8807300cc33184c4806f1adc8654033806e188430f861b19ca00cc3ef842d174900ce01c804f19ca02b401b80210c42187c30d861d0cc600cc14583c90516173c03c87df0d6e4c8c03a90b2806700e40278ce5015a043401b85e70cc6118c13486210c3e186c30e840f0b9e015403c87df174a016c0198425092e2af402e932300fa0fdc1229053104e081c5b7405b974a01e402d87f900eb01ec1ae405b819a0d7201cc04f015a043401b85e70cc6118c13480210c42187c210803902c244448a5808b22a100e6027802119ca043401b85e70cc6118c13480870c42187c30d861d0c0a1c5c01c805b00ea037c81b8f8d1f8a12bc150824881bf022c06f90d31efa3ef4322803f895e0a7c01f875c81bf0c3414e8225174a12dc3c884af022a1e747c08d191ead022e87990db1c1e3f2a03ac24b174a12bc7b2405b815a01e438b905b00b60a7414f8f7480b710f4213807b0ff900e66828ba5232212bc7bf8f551f2a3e2c7078f7a806f179c331804f08c6021c010861b0c3a016c01b91af1a2204a48e885cf23b900de331861b0c3e0084043804f04d2179c231805b007201d421085cf006e4c8c4b591cf235a04a48c440758c3a24ec13480210c42187c30d810d015a1084672808b1dee01e42e787df20ca037c55e81b51a962ee201cc6630c3a186c30f86210042021c02782690bce118c02d807500661c5c17985cf007203a418c810d015a015404582b700f101d6331861b0c3e0084043804f0bce118c02d8075229e4524094915d0b9e457a03ac61b009e09a43958075220e450415a82bb2626476a074d11b224e04a489c40758cc6186c30f8621009e09a42f38463220e46348d890e500ea344a06fd17d21c646847ea963b2205022e878914f229243648868fc901be58ea02dc147004602b402d873302c2457a02dc02327b1013e33184c1009e173c02d86632686187c04582611dd1022e29a87fc809f198c02d9343009d016e010866300b5021e33187a0809f187c0278edd0ffa04cc84a404f809e005c0b2908080eb01146ed405b8bce252202cc05902ca005c8b640599e5a04a478f40578266469202accf9041a125c3954039a6461cac24b839b246900de1fd8419264648d2010c055035a00dc15c8020806f186c01b826720a1008630e861b006e430c07486050cc6187430d862104e2016401b940b00b6099c0d6805500ae01d401c802108861f743ce8d190c86022a010c6630c3a186c310827104ce06b402c80e900aa00dca05805b0bce4a6402b84db09d2008481a8fdf03962124aae8557064a3b2a010c0e909d2136c331861d0c3618841388059006e502c02d8267035a008402a85e72532015c03a80f7010e438c7fb851d070e072c42490c506f20d2c5e540f78f221e7407b808ba18a1474858408780721814a2282290dba021c862851d1f39021e32182c880eb3b347a58f3d0a3a431432186c30591015e2f58605002e3bbc77d8ecd1e96011427184430fba1e74030831f01ee3d2419f885d218900de02a80e900b206b413382710c4201d401b8ecf1da238448f8808a806f01d401086210cc600dc71a9046806f01540d6810700ae03a401c80751c2200dc3c8879903461e743f0805501d2016401081ad04ce022c82b85cf010d022e68c86430a3a003203ac0e900b206b433185e900ea005c35b9373216501d607481ad04e2188430e86051d9e3b7477284e3008a38443cc87e101150156074802100b24ff43318055002e3ec4010805903364ff40d682671f4e1adc03a419ba7fa186c7d9407580b2198ca05805501d2) (q (ReplayFast.packedGroup 6 0x75419581e48143001414181070f4a0092020c00505060f22012c1bb004a0b740a9402582a600140dd80ef050600940dd81d507961a74211838a80030c1c0508001000a051c14180cd00820f24347840f2282476c35c91d48083033402080a129aa51a40008005028e0a0c20783db0d2607a48ec86b923bd03360208001000a051c14180cd03ea0f74a3486ad29ee02b426081f301ae194c32884a5039609ea066c00505061a3c1e480a10226051a050c041000a01e414180a102a20a4c74140a1800a0a0c020807901420c8434983db01cd010600280f9026a0754020838a804704d42c983cd0002045485f809d20da1ae496440018046000413380cc8047000413380218242001414180230041032e0e080cb033e444a010c10b28ca000a000c001000a051c05880ad04e2008414186650c8e1ca407680d502a604f4210816081db001414187290842000a06ac001000a051c010827101621994037811e8013001414180ec800300141418001020200240a9811107a609b443d83c90d1e0354093906481ab0e0c1be80ef037206ec0c481e507220e2c0ef828101aa49fa088c1350002002407c83cd020204ec050815306da03bc002814706fa0e0c0dc8189060e079408882f10e4207f43bc413b826a054c32e8005050604ec0dd813f0cfa104209dc2dd0375049e002828305f60b741cc4009820204540c68115020200141418009032a41b2004c00102020db4077813b0cee049c09a8ca3109e480c16180ef00121ea2093c61b04da049a09dc26d05590406000810104da0ab40028283027e06ec080867d218e042e00282830e51040630d80050506040492c868b0cde539c0854101800a0a0c08092ab0005040695b9456800300140a3810104e6070c066800102760a9c117810f00061e5c17e84328277001414194832a0619bc085c841000500060668003067e04043c7800505061cbc0a38273027608bc08c810f02a61f949fe813d02160f848848f512366017419d8000827b458488882bb21e504ee066815b258d049e00282830d120a243004121800a051c20782a48227103c8634101800a0a0c9ec8101020f00141418147081e0aaa080c0cd295e0e2c0028147081e03bc141800301f200a42c7867b02a6441c8a082e105760cd42188308819b001414193d8819707040cf80171e01014e0778052817322c4162408d8c9614e2029c33704262d8a001c0f9028a0f04077800505061cbc00180cb07c20b841d2814307de4b22001c00505061cbc07c8145011a03340778101017206e400281471c020ad41418003026a07d412a810705c9000e2d683c1000a164c11c823d2b8e05dc0ba87d30faa480c10b873700a6000c10140b981de06e40a282e70202023406680f9000a051c0ef810705ca07d49318135028202e4118410783be0f04a5a886110ce21a46b5878d0fb200140a380530bf604d4a6a81f50629040600280f9028a0f0404680cd01de051c1a08299296a47d417382ff03ea498c09a8dbf06c103e60028126819b03bc066408d800a0a0c0778307028a06e409f808d03c903de051811881df0014077814681d320c40b1804d07cd00160b48005027a04046f587290312496c0fb813481cf1a3c1e490c281cb189412740d7a8360ab4312922c81a3164406840c389b23882055c54d0b09008e06180d701c6008c0c880aa81c70dfc39540d78e52030e011854d01ae030a065c6af071d030e6f580230a9a064412080ca813f470c8bb81ab2375008e07380e5039a008c0c885af0a96173407180e90702304469094911c42011c0618573013e061a074c54b019503960c880e501ee039c2d7854b28c6385ca46829b04ca057439d81130dfa397c08340e78982008a072c02301ca518c26140e58046064407284c90a960b1ca46829b02ba075c0a682270dfa397c94c40e58046064407484c8804742b4072854b024203e4056802301ca152c2a3812101f2072408a8e6b028e039c08a93d507aa0802090c37f022903e6072854b01f20456207884681f303942a580a101f2151c0c881151ca609e41b38cef0a3a069a08ad343034e505413e40f9832203de1c0802100de03e433240e58196064406c80ad028e54640ea9213037101be01092528047008c2a585af032203dc03780e529225174065406f8046152c0e681910d26052c95c93af00dd03de07b80230a9612f2083d29901b903de01180e38a96035e0c886108047035c071802301ee1a4ca0c872c81ef008c0c885470e5a0dfc10f40e3828e039c264905e81af0e0406b80e31bd6008c9bf869305ee05c40568c5307c21abc108805d07ae0682071c0d70322151c08393430a5e045407180f6822b06442a3852f0df605f40118a2f1bb202b406e41078a8e035c0c883670df61bf407181152b3e041a08ac17d1bd503de2a386fb028e039c1108a2f1bb20662071c0231bd5035ea3180d706f603dc34940d781ae152c9b740d78a96064413240c381ae53a405684c480df06442a585af06f6304429585770ae614bc1328155063a0be4197936102420dec60892170d5e038c1ad835700de02b446384190185038e8158e53074e1cac33a821a81870c640cc40ab816602aa031ca05141201061e68dad10ae20e43f9884f0fee47f433d8591095252d434c85a902720104933948b294a1af425c80c3025a) (ReplayFast.packedGroup 6 0x260ae857d01720e8c004401f8d2a4dec0b086b5224a0594783401d9e8e04cc8c3401980b2460402b8f40801b073433b801d012e020c006801900fe010c28d4019801a007428f801f001a0074965933b012e069c991879500ea19341488a1d01aa1c3c187805500621e7c94d806b04da08b4adb8295003200b403c4031810e0114167891b1e29007e006801d0106073400a867700fe007a016c0e7038a4aa4841851f0691007ea7e851a801b007c00e80ef0106025c0e68031001a00b402493230f2a01d450e871300ce0114adb853080d708cc3df903e80cf051499d92a12999012602481a700f2039c954402d801a24d400f803102b601ac3ca807504de287438992a11be9003600f801d012e4044033893503a6186c929932300ea1934138800d0b7200b4a68836719c641ca033d09306923b6c841816d2826428c7f481a500d901260d3941325524cec12984f1002a01ca018c01f003a025c018817703a5010e16994fc803f007404b814d003a025c07692a9003e01c423080750325007e00e80ed2552038c28a80ef012e49ac94c8a1d19f635e40c994cf016d007600f801d00ea01dc3258050803b029c033809f0092010c00f80b5023601c4a2e801c816b010c26240a780861314080409f8086007c26280c28093010c262804e8087007c01e81770086118c0ad404382ee00f400f80430009007e33b929d2552189400f80a7013e01fc2688048814f035420b89b50d1d027e95480db02120504174401fa89e24d400f407782ee1312024c089012e01dc95482f52709010e19e810e802f010c88c9137002e3c1a023d0bb216603fc771403181ee4cea00ec0b5013e00c40248047014e40fc03c817d237a400c8b786c309d200720bec07b120206ac8bc82191ff905de01e807482eb04cc79f4171a3460c2c00b8f2880cb052405980a701c6113422582cd00c903ae07586b90d6e469a0b4c1ab0d7246220a4c169015a05220b4c0e3016603e4050815501c605040374167938e2ab40bd8b4682c731e46478de31605039657d91fb18f102ae1f4817a80df03e403a806f057901cea7e857c809f0474029804f01ca00ac08c95b70041013e080804f04b6038c08d81c7037e038c08e80ab02a9013e027811d00a601cc072ca1d016601d2039c11d0202013c07180e501660552027c0730202047495280f701c607641b681d10316014c0158389009d01ce07181d9023a014c08d861b143a19941c48072809f56dc0274027804e058616d937b0d761adc8d481651e89014602890a08187056c0614039835600e20a8cfc103563efa0a6c03d0a7101960a884d1037e0532000c065000105761b1800080c30184000415b865a00020aac21d0001054e163800082a35854000414d847600020a5d3bd000101b603680008037006c00040d981b20002015c02b000102be0578000828f2cbc0004145835200020a1c209000105061998000827f1024000413d8976000209dce17000104de32b800080e701cc000413596fa0002093c43d000104869058000823f24ec000411da9d2000208accf30001044e77b80008223518c000410ba90e0002084d31f0001041e90c800082034cdc00040f98b5e0002077c5c5000103b62a1800081cf154400040e38a96000206ec5490001036e2ca800081af16c400040d58e4e0002066c4bf0001030e2eb80008173174c00040a18ba2000204bc5cf000102262e680008107172c00040778b8e0002031c5990001014e2cb800080a3424c09490828087010c88b81b11e09010e07f81ab1dfd00f667d800f143900e646482d522361ad488e40239bc20002008c56703f20004008856f076e15e42ba85670012174c1b184bf0e02008c071872b004200f46b340259bb22072011c0010ade159c00488090ba500864db8063142100460048011000215bc2b385d307561c0401c4011802200846508cd90212359a010c0010af20edc2ba856f0ace00242e9807906c6070c1da848500420aa4380868f1b120c5c0cb81371a49008600094dd024a030a008c0010ade0edc2bc85750ace00242e98363097e159c2ba8011086a3494286857a8023070c1da83b70ade159c380857502ce4e1415889d31b1100260048021039a000438085550936153c2408499097e1234349807902ce004469281c30af6020c6b8841b1aee361415180430c6e4d7a008c7010d26332464e8429002100260048021860a00042e787fb039a120424c848d1cb23a3c6a98e3a80130004004854f0399002600085490002159c20985cf00120b1c42482ef00f21c043498d8f11c601446504009800212fc0e64005894a0372001d1ef0003000c0028001004a0a0c955400182a600040778005050602e40de4001800600940048023026a0474a348021078e0a5c000835506e20d32010c02100120c4c3b4823080470024010802505220014011832301b5008e00480010e421de48fe94d8801303bc0108337068a0f1c03b82be8007000c07c8021004a03bc00281470506014c19a8309004600247448097109e0782029c00907d6000c07c8021004a00040d180ef000a0a0c0a380a100a6025c04440a18006548401240418ca200ee01d9298804302840208020814301041bc80028083001414193da807701c401d4025804a00140a38107049a028409a8041000203bc141813f0372)))) (q (q (ReplayFast.packedGroup 6 0x271c01c80f32a42004a00ec005140a12a42038003003a16240188167136e00dc01c81df0b56557c1ef8861246e1cdc3f887cb0cee149426f94a48073001450289c70ed227aa01bc005140a26dc09189da8007001401c80791412000c0af8036800700145028003007752f44ed4039800a281408389f70606282200dc3bb003500de00289b6806300145028a11075e213c017d1fd2abe2822016c39d01d100460088d7a800300140008152803b0fdc00283eb1381006634c867b0fde0414a5d838d0845005e5af91fb1559004e00289f702e6271a007c005002d00260698134800f1abc00e4005800a0464058800f0032073400380830132028c0098009000a14e428a8dcf0afa00b4169802e805b00140038019002614e42f881cd01060024054400f801e00140c98013000a501408b4013805a01d401e9323000a2bc4009402d800a00b2007c00f000a00c2004c009000d003e002800e8067005403c402d805a00c607b933b04c500b600f81d280570f441c1837d190a30ec57d8c19079a164c1f882f103ba532a013c02701c6075c1b6801503e200ac1f5802d05d603940bd816703da2c0a016c9c7140a0fd44db402b802a03244fd4027816602b426280e301b1009604b905e80472da49098c8e803b1eec833401580660054071806f004e050200ac0330286038c00a80db001a04042688483091e009401186cb024d0056057838901c600cc05981d7030a06440c781d902860054347805f012249040b5946f1959005607180b303ae06140ec8143002a017c1e880910d9e51c200ac03301c602cc0ec81d7028633b400a85630ae6135c1028113003a55ac0158eaf017d00ae08981030041007601880f9111a061c14793e90d5d00560a1803301c600ac24180230cc202cc0ec81d7030a06440c7816f026200c467680f902261bfc00e85f9095a00540b593e9005900760898037017e065c16c84ef07ee16b42be961103fe15fc00e81ea806f361c2be8089084100ae059802b009e4afc0c195b7017d00ce0328389006600dc07181d703b2044c092816b009a09f201bc0e303ae06440c7803101f2036c268823f03ce15f405e827b01f210041fd80c080670e14071954b005900c62b38011023900b601687bb00621abc70e80bb1f690036ac3800c806350bc07d400d81ce001c26280db01ce001c085800d2aa605640848141070a1bac0a5804b243500b60578006804f001c262401f800a131200ec0cf003a14f40628afc803b033c29e8ba680230e8c0084019800a42b200bc14f1ebd002600280088027001482f400f81ee4e2a004c0ef2159001e00480070f4600140804009800a0462003c00902aa001a004c005011a0142003c00501f20282002c01701b60334002810d000e4d0c245803b01c2232431885e7007a03b4268891f089a00743dd913d1f4246147eb9105007e474a003c005019a001c680804b19361134004924b0059002600280071a02326c04b800926f60334abc80eb02ae495a004c007019a0014025924b0899001e066800702b6033400793230011003e066864d00e900260668005000e003408682d1001209bc15687c68013010c00240078222005a002c0cd021e003c00380090026025c00281db0d6e0172002c0cd001e001c08780090026001403a803d012e097a009c0cb003200340184005821e002400380130009002600b80cd0076236c2f888f30011004e0768016800f003c06680070bce187c312803b003e025c0164007801e043c00b80cd014a113400a8013000e23cc45a94fd0be2009c04b8075005b01840248032804f57c490b801e800f03342268013000e002400b401f808e007c16d400f819a4c8c020810f019a00b41658277253a009c313800e805b010408780cd2626003c013929d089a58c400980450135009e066800504a2007404b802c802f033400b9323004e00f40668075002d009e00b8039006e025c00b865d019a009c22480550062020402b83970d6e426202bc0570d6e422c09490b280af016c8584031846e1adc0184055812e033482e807d20c100de8368037218d00e6245835e802f00e402a8057002e025c0208060802f033402b934300aa00e4013844900b244ec7c491190076005c8759137095e1944086814902a244f40708079058201ec5f4405980ae015401c804124ad015e0668027089209ac02a8039019a009c224809700ae018402c802d805a3d0c8c18133234d018602491d480b3025c06680270892015404e806880af00e483140558072033400690be807303340138449003a003401e800f0076037c35c8054801f48b40078092803b033401c805700d2096404b80410039015e06686bb00ae010406f4057819a025c02080f48073033401c80490d6a1aec04b911d03564dea01cc0cd0066025c030825926f605a401c4033a3b61ae48a04027804e00cc85f924b004e00cc02485e7019a015c35c9141255200ec06f4057a496009c01980490bce03348ed92a9007601568c7812d2365012602486b50d76450a024d1d70d6e44fa013d24b0bce033404b800d0076009c03a937b00c2066435b86bb01d604a48c24027810a1e8c0134041819a0102022c0d704ee09f412e928c8077033401d4043821a16e2004c0f901b61344004403182e20c2c0948174805b1aec04a401da13e0074096816d1e3d) (ReplayFast.packedGroup 4 0xe0008163000600340918bb9001631a405580fd00122da2005c00101f2004400580231b9204d41a780d3035e3132006c0010006031c09c8162800700040b18b0d0b1e19ec001800d15da0bac4c283e500522b82006c00101f212a4008800b006a389400c8aad035e37241a78ae080070014347814f1ed50006002800100060354006400381f200140008013026e000a009c0dd01f20004009801f027d004e0028001001b022c010400382760082000c00513f600140018a0d002627d4000800d00f1000600280010006283400989f519fa26dc01895530cee078c1f584070e0228140ce89db003627dc3e683752976282200dc0050006283400989f519fa26dc502859100621ba41b9877b02620482009c00500020fac0018a0d006228140098079040e26dc0bc801f0201004e002801313ee0dbc1dd8001080e006c20189eb06ea214401787d28037544c0004013800a00041f58031140a041c03c925b040e26da000c005140a271c2d68001136e0efc0ce83f50ec2276c4f5801313ea0dbca9089f6802700144e380010b5a26dc1df876113d628140ce89db2a42001420389c7000228144db819d13b60fd40018a0d00620ce41114001800a000c5068031000201e400d8cfd13e9000e0028a09000a000c502801d007600c40008079000a)) (q (ReplayFast.packedGroup 3 0x2400c8013000e496c09a800f01f21c040f1925b1b92100c142808f02560b5c1768ed300360094830401b834606dc0d990591fc20c6c0164019800203e40f182eb05be083c62f925b026a03c41ef82850d3216a457680d303ba0abc05b8c57099a0342004c0f90006014c00440138026383403c4013800a00441ba80068007000c008c147001a00ca001c00b0006315a006c001000631e4006921316ad0036000800b0006315c0e783fd072a0f440158418801700040018c8518f20f043e0400381f2000c03181130e56002685680b901ba007a001c00102c6000c0048001103e20a456740098002058c25493831801) (q (ReplayFast.packedGroup 2 0xf549c0946d17e9001e002800d0012317c00a8a8e800b000407c8007000a002c0048b0322ca1f4c3ea8737281a321c26880ed19d1002e00080070006005a002c001000e000c00b8001000a001c001800916062a3c8b28027025e1f4a004d2130001001e003925b0015001e000800302260322001c0110006) (ReplayFast.packedGroup 1 0x1000600140038b4716be005451c800d01aa045408f86770c461a642d4889321962ca4335813d0d19001e00092130002001c0028c5f01aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31070 : (runProg 6 (evenMask 217) (s31070,get4 s31070 0) p31070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h40 h56 h60 h63 h64 h70 h80 h84 h88 h102 h103 h107 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R Z7257 u40 40),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),(R (R Z4865 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),(R (R Z6489 u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z141,Z4024,(R (R Z7444 u16 16) u80 80),Z141⟩,⟨(R u29 Z1044 29),Z5014,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1849,(R (R (R Z5808 u60 60) u102 102) u124 124),Z1849,Z1849⟩,⟨Z2751,Z6654,Z2751,Z2751⟩⟩,⟨⟨Z353,Z4327,(R Z7610 u40 40),Z353⟩,⟨(R u93 Z1299 93),(R Z5167 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,(R (R Z6098 u64 64) u70 70),Z2177,Z2177⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6820 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z539,(R (R Z4698 u60 60) u124 124),(R Z7753 u64 64),Z539⟩,⟨(R u84 Z1447 84),Z5436,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2330 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3456,(R (R Z6970 u64 64) u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7324 u40 40),(R u65 Z26 65)⟩,⟨Z883,(R Z4913 u103 103),Z883,Z883⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5630 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z6540 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,(R Z4087 u102 102),(R (R (R Z7461 u16 16) u40 40) u80 80),Z178⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨Z1866,(R (R Z5972 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u63 Z2802 63),(R Z6700 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4409 u60 60) u124 124),(R (R Z7652 u40 40) u88 88),(R u1 Z420 1)⟩,⟨Z1343,Z5225,Z1343,Z1343⟩,⟨(R u107 Z2225 107),Z6162,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6848 u40 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4748 u60 60) u124 124),Z7777,Z559⟩,⟨(R u93 Z1487 93),(R Z5474 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u102 102),Z6362,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3501,(R Z7023 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3850,(R (R Z7406 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z955,Z4955,Z955,Z955⟩,⟨Z1736,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1736,Z1736⟩,⟨(R u49 Z2589 49),Z6574,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z244 u70 70),Z4147,(R (R Z7479 u16 16) u80 80),(R Z244 u70 70)⟩,⟨Z1167,Z5102,Z1167,Z1167⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6012,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),(R Z6756 u40 40),(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4503 u60 60) u124 124),(R (R Z7681 u64 64) u88 88),Z481⟩,⟨Z1363,(R Z5259 u102 102),Z1363,Z1363⟩,⟨(R (R Z2266 u43 43) u60 60),(R Z6248 u88 88),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨Z3325,(R Z6868 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z594,Z4773,(R Z7804 u40 40),Z594⟩,⟨(R u29 Z1504 29),(R Z5513 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6416,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3566,(R Z7112 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨(R u84 Z1018 84),Z4980,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1811 107),(R Z5730 u103 103),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u84 Z2664 84),(R Z6608 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z320,Z4208,Z7536,Z320⟩,⟨(R u56 Z1210 56),(R (R Z5135 u60 60) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2146,(R (R Z6054 u70 70) u88 88),Z2146,Z2146⟩,⟨Z2965,(R (R Z6788 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z505,(R Z4596 u102 102),(R Z7729 u64 64),Z505⟩,⟨Z1407,(R Z5290 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,(R (R (R Z6935 u16 16) u70 70) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4814,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5540,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),(R Z6452 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3639,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R Z7270 u40 40),(R u1 Z9 1)⟩,⟨(R Z772 u80 80),(R (R (R Z4880 u60 60) u103 103) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1627 u16 16),(R Z5599 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z159,Z4050,(R (R Z7448 u16 16) u80 80),Z159⟩,⟨(R u93 Z1077 93),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,(R Z5821 u103 103),Z1853,Z1853⟩,⟨(R (R Z2781 u102 102) u120 120),Z6662,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z365,(R Z4340 u103 103),(R Z7629 u64 64),Z365⟩,⟨Z1317,(R (R Z5184 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2183,Z6114,Z2183,Z2183⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6824 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z544,(R (R Z4723 u60 60) u124 124),Z7759,Z544⟩,⟨(R u84 Z1456 84),Z5443,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2334 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3463,(R (R Z6976 u70 70) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R Z7341 u88 88),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),Z4922,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5650 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z4094,(R (R (R Z7465 u16 16) u40 40) u80 80),Z182⟩,⟨(R (R Z1142 u70 70) u88 88),Z5066,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u45 Z1873 45),(R Z5982 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6723 u40 40) u70 70),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4434 u102 102),(R (R Z7659 u64 64) u88 88),(R u65 Z441 65)⟩,⟨Z1348,(R (R Z5232 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u107 Z2236 107),Z6182,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6852,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z569,Z4754,Z7783,Z569⟩,⟨(R u93 Z1491 93),(R Z5481 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6376,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3517,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R Z960 u20 20),(R (R Z4963 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1759 u102 102),(R (R Z5699 u60 60) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2603 113),Z6582,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,(R Z4158 u103 103),(R (R Z7484 u16 16) u80 80),Z263⟩,⟨Z1186,(R Z5107 u103 103),Z1186,Z1186⟩,⟨(R (R Z2081 u103 103) u120 120),Z6020,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u49 Z2908 49),Z6766,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z489,Z4527,Z7692,Z489⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨(R u107 Z2273 107),Z6258,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3337,Z6874,Z3337,Z3337⟩⟩,⟨⟨Z606,Z4799,(R Z7809 u40 40),Z606⟩,⟨(R u29 Z1508 29),Z5521,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2472,Z6424,Z2472,Z2472⟩,⟨Z3589,Z7123,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z104 1)⟩,⟨(R u84 Z1025 84),(R (R Z4988 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1821,(R (R Z5750 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R Z6618 u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,(R Z4222 u103 103),(R (R Z7570 u40 40) u88 88),Z329⟩,⟨(R u56 Z1217 56),Z5141,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2156,(R Z6066 u70 70),Z2156,Z2156⟩,⟨Z2991,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z509,(R Z4614 u102 102),Z7736,Z509⟩,⟨Z1411,(R (R Z5310 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R (R (R Z6939 u16 16) u70 70) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z671,(R Z4818 u103 103),Z671,Z671⟩,⟨(R u29 Z1556 29),(R Z5552 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),(R Z6460 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,(R (R (R Z7194 u16 16) u40 40) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R (R (R Z7299 u16 16) u40 40) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4901 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5610,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z165 u20 20),Z4062,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z165 u20 20)⟩,⟨Z1095,(R Z5034 u103 103),Z1095,Z1095⟩,⟨Z1857,(R (R Z5844 u60 60) u124 124),Z1857,Z1857⟩,⟨(R Z2785 u102 102),Z6674,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4360 u60 60) u124 124),(R (R Z7642 u64 64) u88 88),(R (R Z401 u70 70) u80 80)⟩,⟨Z1327,Z5209,Z1327,Z1327⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨Z3198,(R Z6831 u40 40),Z3198,Z3198⟩⟩,⟨⟨(R u107 Z548 107),Z4736,(R Z7767 u64 64),(R u107 Z548 107)⟩,⟨(R u29 Z1471 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,(R (R Z7001 u40 40) u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3800,(R Z7372 u40 40),Z35⟩,⟨(R u84 Z922 84),Z4926,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6558,Z2575,Z2575⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4112 u60 60) u124 124),(R (R Z7469 u16 16) u80 80),(R u84 Z186 84)⟩,⟨(R Z1146 u70 70),Z5089,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1945 u40 40),Z5992,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6734,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4449,(R (R Z7663 u40 40) u88 88),Z459⟩,⟨Z1353,(R Z5238 u102 102),Z1353,Z1353⟩,⟨(R u107 Z2240 107),Z6198,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6857 u40 40),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z579,(R Z4759 u102 102),(R Z7790 u64 64),Z579⟩,⟨(R u93 Z1495 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,(R (R Z7075 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R (R Z7418 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u84 Z969 84),Z4968,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1763 u102 102),(R (R Z5717 u102 102) u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2613 113),Z6590,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z270,Z4164,(R (R (R Z7488 u16 16) u64 64) u80 80),Z270⟩,⟨(R Z1197 u88 88),Z5113,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z6030 u70 70),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u113 Z2933 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z497,(R Z4556 u102 102),(R Z7704 u64 64),Z497⟩,⟨Z1394,Z5275,Z1394,Z1394⟩,⟨Z2281,Z6270,Z2281,Z2281⟩,⟨Z3352,(R Z6880 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R Z613 u80 80),Z4803,Z7824,(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z5527,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2483 u80 80),Z6432,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3613,(R Z7147 u40 40),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R (R Z7435 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),Z4997,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1828,(R (R Z5771 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R (R Z6626 u40 40) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z340,(R (R Z4243 u60 60) u124 124),Z7583,Z340⟩,⟨(R u29 Z1255 29),Z5150,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2164,(R Z6076 u70 70),Z2164,Z2164⟩,⟨(R Z2995 u124 124),Z6802,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z513,(R (R (R Z4638 u60 60) u103 103) u124 124),(R Z7742 u40 40),Z513⟩,⟨Z1416,(R Z5423 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2321 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,(R (R (R Z6944 u16 16) u70 70) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4830 u103 103),Z696,Z696⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5559 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2511 113),(R Z6470 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R (R Z7199 u16 16) u80 80),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7305 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4909,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z5622 u60 60) u102 102) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R Z6532 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4070,(R (R Z7456 u16 16) u80 80),(R u84 Z173 84)⟩,⟨Z1105,(R (R Z5054 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1861,Z5958,Z1861,Z1861⟩,⟨(R u63 (R u56 Z2795 56) 63),Z6692,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4384,(R Z7646 u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1335,(R (R Z5219 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u107 Z2220 107),Z6150,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3206,Z6842,Z3206,Z3206⟩⟩,⟨⟨Z555,Z4740,(R Z7772 u40 40),Z555⟩,⟨(R (R u29 Z1483 29) u61 61),Z5459,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2359 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3495,(R (R Z7011 u40 40) u70 70),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R (R Z7400 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z926,(R (R Z4934 u60 60) u124 124),Z926,Z926⟩,⟨Z1729,(R Z5675 u102 102),Z1729,Z1729⟩,⟨(R u49 Z2579 49),(R Z6566 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4134,(R (R Z7474 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1154,(R Z5094 u103 103),Z1154,Z1154⟩,⟨(R Z1998 u40 40),(R Z6000 u40 40),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2847 56),(R (R Z6749 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z472,Z4470,(R Z7668 u88 88),Z472⟩,⟨Z1357,Z5245,Z1357,Z1357⟩,⟨Z2255,Z6222,Z2255,Z2255⟩,⟨Z3319,(R Z6861 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R Z588 u16 16),Z4766,(R Z7799 u40 40),(R Z588 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6404 u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3547,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z90 1)⟩,⟨Z979,Z4974,Z979,Z979⟩,⟨(R Z1789 u43 43),(R Z5723 u102 102),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2617 113),(R Z6600 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z4183,Z7517,Z310⟩,⟨Z1203,Z5127,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R (R Z6044 u16 16) u70 70) u80 80),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z2952,(R (R Z6784 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z501,(R (R Z4590 u102 102) u103 103),(R Z7709 u40 40),Z501⟩,⟨Z1402,(R Z5283 u102 102),Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z6288,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R (R (R Z6902 u16 16) u70 70) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z617 u80 80),Z4808,(R Z7841 u64 64),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5534 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2487 u80 80),Z6442,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3619,Z7168,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R (R Z7439 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z1039 84),(R Z5004 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z1838,Z1838⟩,⟨(R u56 Z2736 56),Z6638,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4316,(R Z7605 u40 40),(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),(R Z5160 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z6086 u70 70),Z2171,Z2171⟩,⟨(R (R Z3023 u43 43) u60 60),(R Z6810 u40 40),(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩⟩,⟨⟨Z533,(R (R Z4662 u60 60) u124 124),(R Z7746 u40 40),Z533⟩,⟨(R u84 Z1441 84),Z5429,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R (R Z6951 u40 40) u70 70),Z3451,Z3451⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R Z4850 u102 102),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u93 Z1580 93),Z5567,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z6478 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3684,(R Z7219 u40 40),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R Z7265 u40 40),(R u1 Z4 1)⟩,⟨Z750,(R Z4871 u102 102),Z750,Z750⟩,⟨(R u93 Z1593 93),(R Z5590 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z146,(R (R Z4038 u60 60) u124 124),(R (R (R Z7445 u16 16) u40 40) u80 80),Z146⟩,⟨Z1065,(R (R Z5018 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1850,(R Z5809 u102 102),Z1850,Z1850⟩,⟨Z2754,Z6656,Z2754,Z2754⟩⟩,⟨⟨Z354,Z4332,Z7613,Z354⟩,⟨Z1304,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1304,Z1304⟩,⟨Z2178,Z6106,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6821 u40 40) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z541,(R (R Z4699 u60 60) u124 124),Z7754,Z541⟩,⟨(R u84 Z1450 84),Z5438,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3458,(R (R Z6972 u70 70) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3765,(R Z7332 u88 88),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),Z4916,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5635 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6542,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4088 u102 102),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u84 Z179 84)⟩,⟨Z1117,Z5063,Z1117,Z1117⟩,⟨Z1867,Z5974,Z1867,Z1867⟩,⟨(R u63 Z2804 63),(R Z6710 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4410 u60 60) u124 124),(R Z7653 u88 88),(R u1 Z421 1)⟩,⟨Z1344,(R Z5226 u102 102),Z1344,Z1344⟩,⟨(R u107 Z2230 107),(R (R Z6174 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6849,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,Z4749,Z7778,Z565⟩,⟨(R u93 Z1488 93),(R Z5476 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z6366,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3503,(R Z7060 u40 40),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3852,(R (R Z7408 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R Z4957 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1737,(R Z5685 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2590 49),Z6576,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z256,(R Z4154 u102 102),(R (R Z7480 u16 16) u80 80),Z256⟩,⟨Z1171,Z5103,Z1171,Z1171⟩,⟨(R (R Z2078 u102 102) u103 103),Z6014,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u49 Z2895 49),Z6759,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z483,(R (R Z4504 u60 60) u124 124),(R (R Z7684 u64 64) u88 88),Z483⟩,⟨Z1368,(R Z5260 u103 103),Z1368,Z1368⟩,⟨(R u107 Z2269 107),Z6252,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,Z6869,Z3328,Z3328⟩⟩,⟨⟨Z595,Z4774,(R Z7805 u40 40),Z595⟩,⟨(R u29 Z1505 29),Z5514,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2466,(R Z6418 u40 40),Z2466,Z2466⟩,⟨Z3572,(R Z7114 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z101 1)⟩,⟨(R u84 Z1019 84),Z4981,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1814 u103 103),(R (R Z5735 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u84 Z2670 84),(R Z6612 u40 40),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z321,Z4210,Z7547,Z321⟩,⟨(R u56 Z1211 56),Z5136,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2150,(R (R Z6056 u70 70) u88 88),Z2150,Z2150⟩,⟨(R Z2970 u60 60),(R (R Z6789 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z506,(R Z4602 u102 102),(R Z7733 u40 40),Z506⟩,⟨Z1408,(R (R Z5295 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R (R (R Z6936 u16 16) u70 70) u80 80),Z3393,Z3393⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4815,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R Z5543 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2502 49),(R Z6454 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3641,(R (R Z7191 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3733,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z10 1)⟩,⟨(R Z773 u80 80),(R Z4881 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1628 u64 64),(R Z5600 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2525 49),(R Z6502 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z162 u20 20),Z4052,(R (R Z7449 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R u93 Z1082 93),(R Z5027 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨(R Z2782 u120 120),Z6666,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4344,(R (R Z7635 u40 40) u88 88),(R (R Z377 u16 16) u40 40)⟩,⟨Z1321,Z5185,Z1321,Z1321⟩,⟨Z2184,Z6118,Z2184,Z2184⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6825 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4724 u60 60) u124 124),Z7760,(R u107 Z545 107)⟩,⟨(R Z1462 u124 124),(R Z5446 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3464,(R (R Z6979 u70 70) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R (R Z7342 u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z908,Z4923,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5654 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4096,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u84 Z183 84)⟩,⟨(R Z1143 u88 88),Z5068,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5984 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6726 u70 70),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4436 u102 102),(R (R Z7660 u40 40) u88 88),(R u65 Z446 65)⟩,⟨Z1349,Z5233,Z1349,Z1349⟩,⟨(R u107 Z2237 107),Z6184,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z6853,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z573,Z4755,(R Z7786 u64 64),Z573⟩,⟨(R u93 Z1492 93),(R Z5483 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2397 45),Z6378,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3527,(R (R Z7072 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R (R Z7413 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z962,Z4964,Z962,Z962⟩,⟨(R Z1760 u102 102),Z5700,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2604 113),Z6584,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z264,(R Z4159 u103 103),(R (R (R Z7485 u16 16) u64 64) u80 80),Z264⟩,⟨Z1193,Z5108,Z1193,Z1193⟩,⟨(R (R Z2082 u102 102) u120 120),Z6024,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2921 113),Z6770,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z491,(R (R Z4542 u60 60) u124 124),(R Z7696 u64 64),Z491⟩,⟨Z1380,(R Z5268 u102 102),Z1380,Z1380⟩,⟨(R u107 Z2275 107),Z6260,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3339,Z6875,Z3339,Z3339⟩⟩,⟨⟨Z607,Z4800,(R Z7813 u40 40),Z607⟩,⟨(R u29 Z1509 29),(R Z5523 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,Z6426,Z2473,Z2473⟩,⟨Z3591,(R Z7127 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3976,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z1029 84),Z4989,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1822,(R (R Z5753 u102 102) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R Z6620 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,(R Z4223 u103 103),(R Z7572 u88 88),Z331⟩,⟨(R u56 Z1221 56),Z5143,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2157,(R Z6068 u70 70),Z2157,Z2157⟩,⟨Z2992,Z6793,Z2992,Z2992⟩⟩,⟨⟨Z510,(R Z4615 u102 102),Z7737,Z510⟩,⟨Z1412,Z5418,Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3420,(R (R (R Z6941 u16 16) u70 70) u80 80),Z3420,Z3420⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4823 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5554 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2508 113),(R (R Z6462 u40 40) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3649,(R (R Z7195 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R (R Z7300 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4904,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5614 u60 60) u124 124),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z166 u20 20),Z4064,(R (R (R Z7453 u16 16) u40 40) u80 80),(R Z166 u20 20)⟩,⟨Z1098,(R (R Z5039 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1858,(R (R Z5850 u60 60) u124 124),Z1858,Z1858⟩,⟨(R (R Z2786 u102 102) u120 120),Z6676,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4364,(R Z7643 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1328,Z5211,Z1328,Z1328⟩,⟨Z2188,(R Z6138 u40 40),Z2188,Z2188⟩,⟨Z3199,Z6839,Z3199,Z3199⟩⟩,⟨⟨Z550,Z4737,(R Z7769 u40 40),Z550⟩,⟨(R u29 Z1473 29),(R Z5455 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,(R Z7004 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7374 u40 40),(R u1 Z36 1)⟩,⟨(R u84 Z923 84),(R Z4928 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5660 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4122,(R (R Z7470 u16 16) u80 80),(R u84 Z187 84)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5090,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z1946 u40 40),Z5994,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6735,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z460,(R (R Z4458 u60 60) u124 124),(R (R Z7664 u40 40) u88 88),Z460⟩,⟨Z1354,(R Z5239 u103 103),Z1354,Z1354⟩,⟨(R u107 Z2241 107),(R Z6202 u40 40),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6858 u40 40),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z580,(R Z4760 u103 103),(R Z7793 u64 64),Z580⟩,⟨(R u93 Z1496 93),Z5492,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6390,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3542,(R (R Z7077 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3875,(R (R Z7419 u16 16) u80 80),(R Z87 u70 70)⟩,⟨(R u84 Z970 84),(R Z4970 u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,(R Z5718 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6592,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,(R (R Z4178 u60 60) u124 124),(R Z7500 u64 64),Z300⟩,⟨(R Z1198 u88 88),Z5117,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6034 u70 70),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z498,(R Z4560 u103 103),(R Z7705 u40 40),Z498⟩,⟨Z1395,(R (R Z5277 u102 102) u103 103),Z1395,Z1395⟩,⟨Z2283,Z6278,Z2283,Z2283⟩,⟨Z3355,(R (R (R Z6886 u16 16) u70 70) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z614 u80 80),(R Z4804 u102 102),Z7833,(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2484 u80 80),Z6434,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3614,(R Z7148 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z125 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z4999 u60 60) u124 124),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1832,Z5772,Z1832,Z1832⟩,⟨(R u113 Z2726 113),(R (R Z6628 u40 40) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,(R (R Z4244 u60 60) u124 124),(R Z7587 u64 64),Z343⟩,⟨(R u29 Z1267 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2165,(R Z6078 u70 70),Z2165,Z2165⟩,⟨(R Z2996 u124 124),Z6803,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z518,(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7743 u40 40),Z518⟩,⟨Z1419,Z5424,Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3430,(R Z6948 u70 70),Z3430,Z3430⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4831,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u29 Z1567 29),(R Z5561 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),(R Z6472 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R (R Z7200 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4910,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5623 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6534,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z174,Z4075,(R (R Z7457 u16 16) u80 80),Z174⟩,⟨Z1107,Z5058,Z1107,Z1107⟩,⟨Z1862,Z5962,Z1862,Z1862⟩,⟨(R u63 (R u56 Z2796 56) 63),Z6694,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4388 u102 102),(R Z7647 u88 88),(R u1 Z408 1)⟩,⟨Z1336,Z5220,Z1336,Z1336⟩,⟨(R u107 Z2222 107),Z6154,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3207,Z6843,Z3207,Z3207⟩⟩,⟨⟨(R u107 Z556 107),(R Z4742 u102 102),(R Z7773 u40 40),(R u107 Z556 107)⟩,⟨(R u93 Z1484 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z6354 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,(R (R Z7012 u40 40) u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R (R Z7401 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z928,Z4935,Z928,Z928⟩,⟨Z1730,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2586 49),(R Z6568 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4136,(R (R Z7475 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1155,Z5095,Z1155,Z1155⟩,⟨(R Z1999 u40 40),Z6004,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u56 Z2853 56),Z6750,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z475,Z4476,(R Z7673 u88 88),Z475⟩,⟨Z1358,(R Z5250 u103 103),Z1358,Z1358⟩,⟨Z2257,(R (R Z6233 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3320,Z6863,Z3320,Z3320⟩⟩,⟨⟨(R Z590 u16 16),Z4769,(R Z7800 u40 40),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),Z5509,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6410,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3555,Z7091,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z980,(R (R Z4976 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1791 u43 43),(R Z5725 u103 103),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2626,(R Z6602 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z314,Z4194,(R Z7521 u64 64),Z314⟩,⟨Z1204,(R Z5129 u102 102),Z1204,Z1204⟩,⟨Z2136,(R Z6046 u70 70),Z2136,Z2136⟩,⟨Z2953,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z502,(R (R Z4591 u102 102) u103 103),(R Z7710 u40 40),Z502⟩,⟨Z1404,(R Z5285 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R (R (R Z6932 u16 16) u70 70) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z618,(R (R Z4810 u60 60) u124 124),(R Z7845 u64 64),Z618⟩,⟨(R u93 Z1533 93),Z5535,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6444,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3620,(R (R Z7173 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R (R Z7441 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5007,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1845,(R Z5797 u102 102),Z1845,Z1845⟩,⟨(R u56 Z2748 56),Z6640,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z350 u103 103),Z4318,(R Z7607 u40 40),(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R Z6088 u70 70),Z2174,Z2174⟩,⟨(R u107 Z3041 107),Z6813,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z535 u43 43),(R (R Z4663 u60 60) u124 124),Z7748,(R Z535 u43 43)⟩,⟨Z1442,Z5432,Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z6956 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z724,(R (R Z4856 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),(R Z6480 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3688,(R (R Z7237 u64 64) u88 88),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7266 u40 40),(R u1 Z7 1)⟩,⟨Z767,(R (R (R Z4873 u60 60) u102 102) u124 124),Z767,Z767⟩,⟨(R Z1604 u127 127),Z5593,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2522,Z6494,Z2522,Z2522⟩⟩,⟨⟨Z148,(R (R Z4039 u60 60) u124 124),(R (R Z7446 u16 16) u80 80),Z148⟩,⟨(R u93 Z1070 93),(R (R Z5021 u102 102) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,(R (R (R Z5814 u60 60) u102 102) u124 124),Z1851,Z1851⟩,⟨Z2769,Z6658,Z2769,Z2769⟩⟩,⟨⟨Z356,(R Z4334 u102 102),Z7619,Z356⟩,⟨Z1307,(R (R Z5175 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2179,Z6108,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6822 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4700 u60 60) u124 124),Z7755,(R u107 Z542 107)⟩,⟨Z1451,(R (R Z5440 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2332 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,(R (R Z6973 u70 70) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R Z7333 u88 88),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),(R (R Z4918 u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5644 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6544,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z180,(R Z4091 u103 103),(R (R (R Z7463 u16 16) u40 40) u80 80),Z180⟩,⟨Z1119,(R Z5064 u102 102),Z1119,Z1119⟩,⟨Z1868,Z5978,Z1868,Z1868⟩,⟨(R u63 Z2805 63),(R (R (R Z6716 u16 16) u70 70) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4411 u60 60) u124 124),(R Z7654 u88 88),(R u65 Z434 65)⟩,⟨Z1345,(R Z5227 u103 103),Z1345,Z1345⟩,⟨(R u107 Z2233 107),(R (R Z6176 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6850,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4751,(R Z7781 u64 64),Z567⟩,⟨(R u93 Z1489 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6368,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3505,Z7064,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R (R Z7409 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z958 u20 20),(R Z4958 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1752,Z5688,Z1752,Z1752⟩,⟨(R u49 Z2591 49),Z6578,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,(R Z4155 u102 102),(R (R Z7481 u16 16) u80 80),Z261⟩,⟨Z1172,Z5104,Z1172,Z1172⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6016,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u49 Z2901 49),Z6760,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z486,(R Z4519 u102 102),(R (R Z7686 u64 64) u88 88),Z486⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R u107 Z2270 107),Z6254,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3331,Z6870,Z3331,Z3331⟩⟩,⟨⟨Z600,(R Z4775 u102 102),(R Z7806 u40 40),Z600⟩,⟨(R u29 Z1506 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,(R Z6420 u40 40),Z2467,Z2467⟩,⟨Z3574,(R (R Z7117 u64 64) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z102 1)⟩,⟨(R u84 Z1023 84),(R Z4983 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1818,(R (R Z5744 u60 60) u124 124),Z1818,Z1818⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6614 u40 40),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z323,(R Z4218 u102 102),(R Z7560 u64 64),Z323⟩,⟨Z1215,(R Z5139 u102 102),Z1215,Z1215⟩,⟨Z2151,(R Z6058 u70 70),Z2151,Z2151⟩,⟨Z2979,(R (R Z6790 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z507,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7734,Z507⟩,⟨Z1409,(R (R Z5304 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R (R (R Z6937 u16 16) u70 70) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4816,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),(R Z6456 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R (R Z7192 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R (R Z7296 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R Z774 u80 80),(R (R Z4886 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5603,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6504 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z163,Z4055,(R (R Z7450 u16 16) u80 80),Z163⟩,⟨(R u93 Z1083 93),(R Z5029 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,(R Z5830 u103 103),Z1855,Z1855⟩,⟨(R (R Z2783 u102 102) u120 120),Z6668,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z386,(R (R Z4357 u60 60) u124 124),(R Z7638 u88 88),Z386⟩,⟨Z1322,(R (R Z5190 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2185,(R Z6122 u88 88),Z2185,Z2185⟩,⟨(R Z3183 u61 61),(R Z6826 u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z546,Z4733,(R Z7762 u64 64),Z546⟩,⟨(R u29 Z1468 29),Z5447,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3465,(R (R (R Z6981 u64 64) u70 70) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R Z7345 u40 40),(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z4924,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5655 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4110 u60 60) u124 124),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R u84 Z184 84)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5070 u60 60) u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5986,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6731,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4439 u103 103),(R (R Z7661 u40 40) u88 88),(R u65 Z447 65)⟩,⟨Z1350,Z5236,Z1350,Z1350⟩,⟨(R u107 Z2238 107),(R Z6188 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4756,Z7787,Z574⟩,⟨(R u93 Z1493 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6382,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3531,(R (R Z7073 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R (R Z7414 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),Z4966,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1761 u102 102),(R (R Z5705 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2605 113),Z6586,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z265,(R Z4160 u103 103),(R (R Z7486 u16 16) u80 80),Z265⟩,⟨(R Z1195 u88 88),Z5110,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z6774,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z492,(R (R Z4543 u60 60) u124 124),(R Z7697 u40 40),Z492⟩,⟨Z1381,Z5270,Z1381,Z1381⟩,⟨(R u107 Z2277 107),(R Z6262 u40 40),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3341,(R Z6877 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z611,Z4801,Z7818,Z611⟩,⟨(R u29 Z1510 29),(R Z5524 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2475,Z6428,Z2475,Z2475⟩,⟨Z3595,(R Z7129 u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z1030 84),Z4991,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1826,(R (R (R Z5758 u60 60) u102 102) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2713 113),(R Z6622 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,(R Z4224 u103 103),(R Z7576 u88 88),Z332⟩,⟨(R Z1222 u20 20),(R (R Z5145 u60 60) u124 124),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2158,(R (R Z6070 u40 40) u70 70),Z2158,Z2158⟩,⟨(R Z2993 u124 124),Z6797,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z511,(R Z4616 u102 102),(R Z7740 u64 64),Z511⟩,⟨Z1413,Z5419,Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,(R (R (R Z6942 u16 16) u70 70) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z694 u16 16),Z4827,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z6464 u40 40) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3651,(R (R Z7197 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R (R Z7302 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4906,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,(R (R Z5617 u102 102) u103 103),Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4065,(R (R Z7454 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z1099,(R (R Z5048 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1859,(R (R Z5866 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2787,Z6680,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4372,(R (R Z7644 u40 40) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1329,(R Z5213 u102 102),Z1329,Z1329⟩,⟨(R u107 Z2217 107),Z6142,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3201,(R Z6840 u40 40),Z3201,Z3201⟩⟩,⟨⟨(R u107 Z551 107),Z4738,(R Z7770 u40 40),(R u107 Z551 107)⟩,⟨(R u29 Z1474 29),(R Z5456 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,(R Z7006 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,Z7378,(R u1 Z37 1)⟩,⟨(R u84 Z924 84),(R Z4929 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6562,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z189,Z4124,(R (R Z7472 u16 16) u80 80),Z189⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨(R Z1948 u40 40),Z5996,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2841 56),Z6743,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z465,(R (R Z4459 u60 60) u124 124),(R (R Z7665 u40 40) u88 88),Z465⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3317,(R Z6859 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z581,Z4761,(R Z7797 u40 40),Z581⟩,⟨(R u93 Z1497 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,(R Z6400 u64 64),Z2435,Z2435⟩,⟨Z3543,(R (R Z7078 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R (R Z7421 u16 16) u80 80),Z88⟩,⟨(R u84 Z971 84),(R Z4971 u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1771,(R Z5720 u102 102),Z1771,Z1771⟩,⟨(R u113 Z2615 113),Z6594,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,(R (R Z4179 u60 60) u124 124),(R Z7503 u88 88),Z308⟩,⟨(R Z1199 u88 88),Z5120,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6038 u70 70),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,(R (R Z4577 u60 60) u124 124),(R Z7707 u40 40),Z499⟩,⟨Z1396,(R Z5280 u102 102),Z1396,Z1396⟩,⟨Z2286,Z6280,Z2286,Z2286⟩,⟨Z3357,(R Z6898 u70 70),Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4805 u103 103),(R Z7836 u64 64),Z615⟩,⟨(R u93 Z1530 93),Z5530,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2485 u80 80),Z6438,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3615,Z7153,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R (R Z7437 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5000,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1833,(R (R Z5780 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2731,Z6630,Z2731,Z2731⟩⟩,⟨⟨Z347,Z4313,(R Z7589 u40 40),Z347⟩,⟨Z1278,(R (R Z5157 u102 102) u103 103),Z1278,Z1278⟩,⟨Z2166,(R Z6082 u70 70),Z2166,Z2166⟩,⟨(R Z2998 u124 124),(R Z6806 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z524,(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z7744 u40 40),Z524⟩,⟨Z1425,Z5426,Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R Z6949 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z4835 u60 60) u124 124),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2513 113),(R Z6474 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7320 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4911,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5627 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6536,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4079,(R (R Z7459 u16 16) u80 80),(R u84 Z175 84)⟩,⟨Z1108,Z5059,Z1108,Z1108⟩,⟨Z1863,Z5964,Z1863,Z1863⟩,⟨(R u56 Z2797 56),Z6696,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4390 u103 103),(R Z7648 u88 88),(R u1 Z414 1)⟩,⟨Z1337,Z5222,Z1337,Z1337⟩,⟨(R u107 Z2223 107),Z6156,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3208,Z6844,Z3208,Z3208⟩⟩,⟨⟨(R u107 Z557 107),(R Z4743 u103 103),(R Z7774 u40 40),(R u107 Z557 107)⟩,⟨(R u93 Z1485 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z6356 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,(R Z7017 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R (R Z7402 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z934,Z4952,Z934,Z934⟩,⟨Z1734,(R Z5680 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2587 49),(R Z6570 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4138,(R (R Z7477 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1158,(R (R Z5099 u60 60) u124 124),Z1158,Z1158⟩,⟨(R Z2001 u40 40),Z6008,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6751,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4501 u60 60) u124 124),(R Z7674 u88 88),Z476⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨Z2260,(R (R Z6234 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3321,Z6864,Z3321,Z3321⟩⟩,⟨⟨(R Z591 u16 16),Z4770,(R Z7801 u40 40),(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),Z5510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6412,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3561,(R Z7094 u64 64),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨Z988,Z4977,Z988,Z988⟩,⟨(R u107 Z1799 107),(R Z5727 u103 103),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2628,(R Z6604 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z315,Z4196,Z7527,Z315⟩,⟨(R u56 Z1205 56),(R Z5130 u103 103),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2138,(R Z6048 u70 70),Z2138,Z2138⟩,⟨Z2956,(R (R Z6786 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z503,(R (R Z4592 u102 102) u103 103),Z7713,Z503⟩,⟨Z1405,(R Z5287 u103 103),Z1405,Z1405⟩,⟨(R u45 Z2303 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,(R (R (R Z6933 u16 16) u70 70) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4811,(R Z7847 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5537,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2493 49),(R Z6446 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3632,(R Z7180 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R (R Z7442 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5009 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1846,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1846,Z1846⟩,⟨(R u56 Z2749 56),Z6648,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4320,(R Z7608 u40 40),(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),(R Z5163 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,(R Z6090 u70 70),Z2175,Z2175⟩,⟨(R u107 Z3045 107),Z6815,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z536 u43 43),(R (R Z4664 u60 60) u124 124),Z7749,(R Z536 u43 43)⟩,⟨(R u84 Z1444 84),(R Z5434 u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2328 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,(R (R Z6958 u64 64) u70 70),Z3454,Z3454⟩⟩,⟨⟨(R Z745 u16 16),(R Z4859 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R Z6484 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3697,(R Z7249 u40 40),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3726,(R Z7267 u40 40),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),(R Z4874 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,(R (R Z5595 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z150,(R (R Z4040 u60 60) u124 124),(R (R Z7447 u16 16) u80 80),Z150⟩,⟨(R u93 Z1076 93),(R Z5024 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1852,Z1852⟩,⟨Z2778,Z6660,Z2778,Z2778⟩⟩,⟨⟨Z359,(R Z4336 u102 102),(R Z7626 u64 64),Z359⟩,⟨Z1310,Z5176,Z1310,Z1310⟩,⟨Z2182,(R (R Z6110 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3158,(R Z6823 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z543,(R (R Z4722 u60 60) u124 124),(R Z7758 u64 64),Z543⟩,⟨(R u84 Z1453 84),Z5441,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2333 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3462,(R (R (R Z6974 u40 40) u70 70) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R (R Z7335 u40 40) u88 88),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),Z4919,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5645,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6546,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4092 u103 103),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u84 Z181 84)⟩,⟨Z1139,(R Z5065 u103 103),Z1139,Z1139⟩,⟨Z1870,Z5980,Z1870,Z1870⟩,⟨(R u63 Z2807 63),(R (R Z6719 u70 70) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4412 u60 60) u124 124),(R Z7655 u88 88),(R u65 Z440 65)⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨(R u107 Z2235 107),Z6178,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3306,Z6851,Z3306,Z3306⟩⟩,⟨⟨Z568,Z4753,Z7782,Z568⟩,⟨(R u93 Z1490 93),(R Z5479 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6374,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,(R (R Z7069 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3857,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨(R Z959 u20 20),Z4961,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1753,(R (R Z5690 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2602 113),Z6580,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,(R Z4156 u102 102),(R (R (R Z7482 u16 16) u64 64) u80 80),Z262⟩,⟨Z1173,(R Z5106 u102 102),Z1173,Z1173⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6018,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u49 Z2907 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z488,(R Z4522 u103 103),(R Z7689 u40 40),Z488⟩,⟨Z1370,(R (R Z5265 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u107 Z2272 107),Z6256,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3335,(R Z6873 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z605,(R (R Z4781 u60 60) u124 124),(R Z7808 u40 40),Z605⟩,⟨(R u29 Z1507 29),Z5519,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2469,Z6422,Z2469,Z2469⟩,⟨Z3575,(R Z7120 u40 40),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨(R u84 Z1024 84),Z4986,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1820,Z5745,Z1820,Z1820⟩,⟨Z2681,(R Z6616 u40 40),Z2681,Z2681⟩⟩,⟨⟨Z328,(R Z4220 u102 102),(R Z7567 u88 88),Z328⟩,⟨(R u56 Z1216 56),(R Z5140 u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2152,(R Z6062 u70 70),Z2152,Z2152⟩,⟨Z2990,(R (R Z6791 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z508,(R (R (R Z4612 u60 60) u102 102) u124 124),Z7735,Z508⟩,⟨Z1410,Z5305,Z1410,Z1410⟩,⟨(R u109 Z2316 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,(R (R (R (R Z6938 u16 16) u40 40) u70 70) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4817 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5551 u102 102) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z6458 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R (R Z7193 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R (R Z7298 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z776,(R (R Z4895 u60 60) u124 124),Z776,Z776⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5605 u60 60) u124 124),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z6512,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z164 u20 20),Z4061,(R (R Z7451 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u93 Z1088 93),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1856,Z1856⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6672 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z4358 u60 60) u124 124),(R Z7641 u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1323,Z5208,Z1323,Z1323⟩,⟨Z2186,Z6130,Z2186,Z2186⟩,⟨Z3195,(R (R Z6828 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u107 Z547 107),Z4734,(R Z7765 u64 64),(R u107 Z547 107)⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,(R Z6987 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7354 u40 40),(R u65 Z34 65)⟩,⟨(R u84 Z921 84),Z4925,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5656,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6556,Z2574,Z2574⟩⟩,⟨⟨Z185,(R (R Z4111 u60 60) u124 124),(R (R Z7468 u16 16) u80 80),Z185⟩,⟨(R (R Z1145 u70 70) u88 88),Z5088,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1943,Z5990,Z1943,Z1943⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6733 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z455,Z4442,(R (R Z7662 u40 40) u88 88),Z455⟩,⟨Z1352,Z5237,Z1352,Z1352⟩,⟨(R u107 Z2239 107),Z6194,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6856 u40 40),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z575,Z4757,Z7788,Z575⟩,⟨(R u93 Z1494 93),(R Z5486 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6384,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3536,(R (R (R Z7074 u16 16) u40 40) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R (R (R Z7415 u16 16) u40 40) u80 80),(R u65 Z70 65)⟩,⟨(R u84 Z968 84),Z4967,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1762,(R (R Z5714 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2612 113),Z6588,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z4162,(R (R (R Z7487 u16 16) u64 64) u80 80),Z267⟩,⟨(R Z1196 u88 88),(R (R Z5112 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2107 u43 43),(R Z6028 u64 64),(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u113 Z2928 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z496,(R (R Z4544 u60 60) u124 124),Z7700,Z496⟩,⟨Z1389,(R (R Z5274 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2279,(R Z6264 u40 40),Z2279,Z2279⟩,⟨Z3351,Z6878,Z3351,Z3351⟩⟩,⟨⟨(R Z612 u80 80),Z4802,Z7823,(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),Z5525,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,Z6430,Z2478,Z2478⟩,⟨Z3596,(R Z7145 u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R (R Z7434 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z1031 84),(R Z4994 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1827,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2714 113),(R Z6624 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,(R (R Z4242 u60 60) u124 124),(R Z7580 u40 40),Z334⟩,⟨Z1254,Z5146,Z1254,Z1254⟩,⟨Z2162,(R Z6074 u70 70),Z2162,Z2162⟩,⟨(R Z2994 u124 124),Z6801,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,(R Z4624 u103 103),(R Z7741 u40 40),Z512⟩,⟨Z1414,Z5420,Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,(R (R (R Z6943 u16 16) u70 70) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z695 u16 16),(R Z4829 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5557 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R Z6468 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3671,(R (R Z7198 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7304 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4907,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1645,(R Z5620 u102 102),Z1645,Z1645⟩,⟨(R u49 Z2531 49),Z6528,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,Z4068,(R (R Z7455 u16 16) u80 80),Z172⟩,⟨Z1101,Z5049,Z1101,Z1101⟩,⟨Z1860,(R Z5954 u70 70),Z1860,Z1860⟩,⟨(R u56 Z2794 56),Z6690,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4378,(R Z7645 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1330,(R Z5214 u103 103),Z1330,Z1330⟩,⟨(R u107 Z2219 107),Z6146,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3205,Z6841,Z3205,Z3205⟩⟩,⟨⟨(R u107 Z554 107),Z4739,(R Z7771 u40 40),(R u107 Z554 107)⟩,⟨(R u29 Z1475 29),Z5457,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,(R (R Z7009 u40 40) u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z38 1)⟩,⟨(R u84 Z925 84),Z4932,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1723,(R (R Z5669 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4130,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z195 1)⟩,⟨Z1152,(R Z5093 u102 102),Z1152,Z1152⟩,⟨Z1996,(R Z5998 u40 40),Z1996,Z1996⟩,⟨(R u56 Z2844 56),Z6745,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z471,(R (R Z4460 u60 60) u124 124),(R Z7667 u88 88),Z471⟩,⟨Z1356,(R (R Z5244 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2253,Z6210,Z2253,Z2253⟩,⟨Z3318,(R Z6860 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z585,(R (R Z4765 u60 60) u124 124),(R Z7798 u40 40),Z585⟩,⟨(R u93 Z1498 93),Z5501,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6402 u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3546,(R (R Z7080 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3877,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R u84 Z972 84),Z4972,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1788,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,(R (R Z4180 u60 60) u124 124),(R Z7509 u88 88),Z309⟩,⟨Z1200,(R (R Z5124 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R (R Z6042 u16 16) u70 70) u80 80),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2946,(R (R Z6783 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z500,(R (R Z4580 u60 60) u124 124),(R Z7708 u40 40),Z500⟩,⟨Z1401,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1401,Z1401⟩,⟨(R Z2294 u124 124),Z6282,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3359,(R (R Z6900 u64 64) u70 70),Z3359,Z3359⟩⟩,⟨⟨(R Z616 u80 80),Z4806,(R Z7839 u64 64),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5533 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2486 u80 80),Z6440,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3618,Z7159,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R (R Z7438 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5003 u102 102),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1834,(R (R Z5786 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2734,Z6636,Z2734,Z2734⟩⟩,⟨⟨(R Z348 u103 103),Z4314,(R Z7597 u40 40),(R Z348 u103 103)⟩,⟨(R u93 Z1281 93),(R Z5158 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R Z6084 u70 70),Z2170,Z2170⟩,⟨Z2999,Z6809,Z2999,Z2999⟩⟩,⟨⟨Z529,(R Z4644 u103 103),(R Z7745 u40 40),Z529⟩,⟨Z1440,(R (R Z5428 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R Z6950 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4846 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5564 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2514 113),(R Z6476 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3680,Z7210,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7323,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6538 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4086 u102 102),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u84 Z177 84)⟩,⟨Z1111,Z5061,Z1111,Z1111⟩,⟨Z1864,(R (R Z5970 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u63 Z2801 63),(R Z6698 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4392 u103 103),(R (R Z7651 u64 64) u88 88),(R u1 Z415 1)⟩,⟨Z1341,Z5224,Z1341,Z1341⟩,⟨(R u107 Z2224 107),Z6158,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3209,(R Z6847 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u107 Z558 107),Z4744,Z7776,(R u107 Z558 107)⟩,⟨(R u93 Z1486 93),(R (R Z5473 u102 102) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6358,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3500,(R (R Z7021 u64 64) u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R (R (R Z7403 u16 16) u40 40) u80 80),(R u1 Z42 1)⟩,⟨Z936,Z4954,Z936,Z936⟩,⟨Z1735,(R Z5682 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6572 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4140,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z239 65)⟩,⟨Z1160,Z5100,Z1160,Z1160⟩,⟨Z2074,Z6010,Z2074,Z2074⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z6755,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4502 u60 60) u124 124),(R (R Z7677 u64 64) u88 88),Z478⟩,⟨Z1360,(R (R Z5255 u60 60) u124 124),Z1360,Z1360⟩,⟨(R (R Z2265 u43 43) u60 60),Z6238,(R (R Z2265 u43 43) u60 60),(R (R Z2265 u43 43) u60 60)⟩,⟨Z3323,Z6865,Z3323,Z3323⟩⟩,⟨⟨Z593,Z4771,(R Z7803 u40 40),Z593⟩,⟨(R u29 Z1503 29),(R Z5512 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6414,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3564,(R Z7108 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u1 Z99 1)⟩,⟨(R u84 Z1017 84),Z4979,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1800 107),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6606 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z317,Z4200,Z7534,Z317⟩,⟨Z1209,Z5133,Z1209,Z1209⟩,⟨Z2145,(R Z6050 u70 70),Z2145,Z2145⟩,⟨Z2964,(R (R Z6787 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z504,(R Z4595 u102 102),(R Z7726 u64 64),Z504⟩,⟨Z1406,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1406,Z1406⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6296 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3382,(R (R (R (R Z6934 u16 16) u70 70) u80 80) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4813,(R Z7850 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),(R Z6448 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3633,Z7183,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,(R Z4016 u102 102),(R (R (R Z7443 u16 16) u64 64) u80 80),Z139⟩,⟨Z1042,Z5010,Z1042,Z1042⟩,⟨Z1847,(R Z5800 u102 102),Z1847,Z1847⟩,⟨(R u56 Z2750 56),(R Z6652 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4326,(R Z7609 u40 40),(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),(R Z5165 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,(R Z6094 u70 70),Z2176,Z2176⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6819 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z537 u43 43),Z4668,Z7750,(R Z537 u43 43)⟩,⟨Z1445,(R Z5435 u103 103),Z1445,Z1445⟩,⟨Z2329,(R (R Z6322 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3455,(R Z6968 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R Z747 u16 16),(R Z4860 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5579,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6488 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3704,Z7253,Z3704,Z3704⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31070 ok31070)
