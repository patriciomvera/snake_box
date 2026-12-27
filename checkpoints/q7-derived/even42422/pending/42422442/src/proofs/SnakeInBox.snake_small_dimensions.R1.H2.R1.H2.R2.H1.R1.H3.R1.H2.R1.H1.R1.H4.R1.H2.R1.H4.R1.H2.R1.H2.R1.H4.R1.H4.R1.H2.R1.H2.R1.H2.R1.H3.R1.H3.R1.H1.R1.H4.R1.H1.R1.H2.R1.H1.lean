import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34150 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 17181884534) (lf 57349)) (node (lf 1302683) (lf 6715317483540607893520) (lf 1302683) (lf 1302683)) (node (lf 11953868501719538221060) (lf 116559775957036) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1621353597059760200) (lf 16846225512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11208351879) (lf 810727102260609040) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 1080980468465827856) (lf 15772000427) (lf 15772000427)) (node (lf 1486246156182241290) (lf 1080980470344876076) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16577896691) (lf 1130522266879852612) (lf 16577896691) (lf 16577896691))) (node (node (lf 87420906365067) (lf 1144021518205829148) (lf 87420906365067) (lf 87420906365067)) (node (lf 99517816152213) (lf 7379562404179991855128) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368585) (lf 1080980472223924296) (lf 14564368585) (lf 14564368585)) (node (lf 2056427) (lf 9127460872) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 131953073610798) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056383) (lf 7822284264148849655836) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 747682759824424974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 101165136543766) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335429) (lf 3342701) (lf 1044942872669454404) (lf 1335429)) (node (lf 10551960982613777399830) (lf 9371657637358869921808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12027736542807803314182) (lf 16107601972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 891802896575283236) (lf 1941613) (lf 1941613))) (node (node (lf 84122371432581) (lf 734173610880778264) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763674252) (lf 6346391613663047041048) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 184723389874192) (lf 8265006131814288850990) (lf 184723389874192) (lf 184723389874192)) (node (lf 16443416757) (lf 1130533262130511942) (lf 16443416757) (lf 16443416757))) (node (node (lf 6420178585566483398790) (lf 900827138461597726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 6420178592157042720796) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 828747552714588168) (lf 778323) (lf 778323)) (node (lf 17249067201) (lf 8560181037701221892104) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256524826167014998022) (lf 864791188510081078) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094009373) (lf 100066161770526) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 118758262374436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 1153052360986968152) (lf 1409392645)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 16107864148) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648386740300103726) (lf 882796796832153638) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1155085) (lf 131951596167192) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 116558433779736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530437) (lf 7822284277342989189172) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023655) (lf 138005219033168) (lf 2023655) (lf 2023655))) (node (node (lf 9731948684) (lf 12214362166) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651826838) (lf 123155772080156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843421) (lf 1107970729612066824) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 135249326424076) (lf 3547567) (lf 3547567))) (node (node (lf 12282159239) (lf 131954818703432) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 7084333437505344225310) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 10066550806) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 13153992772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 9371756716550672252944) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135164195684672269221896) (lf 1080962878158569516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911023) (lf 882806692436803640) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 878300893853155356) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388627) (lf 7822203197156533583896) (lf 12282388627) (lf 12282388627)) (node (lf 14564352151) (lf 7822320307239519846454) (lf 14564352151) (lf 14564352151)) (node (lf 17248985305) (lf 76974940848136) (lf 17248985305) (lf 17248985305))) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 7822203199355556839452) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474265) (lf 891797947766325260) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211543) (lf 675621313334919188) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 5756068777307456864272) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047702584) (lf 7379562407478526738462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 16845684774) (lf 6912794663) (lf 6912794663)) (node (lf 3244369) (lf 16509747280) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 90119) (lf 3162467) (lf 8560181053094384680996) (lf 90119)) (node (lf 10478020865789331144716) (lf 1080949682139791376) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14295834821) (lf 98967723868206) (lf 14295834821) (lf 14295834821)) (node (lf 132506789404873) (lf 16846274670) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13356032135) (lf 900809545336029200) (lf 13356032135) (lf 13356032135)) (node (lf 3020251149) (lf 85772107743256) (lf 3020251149) (lf 3020251149)) (node (lf 15839494340) (lf 7822230230848925761582) (lf 15839494340) (lf 15839494340)) (node (lf 9224480056519836713138) (lf 1071964473856475204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387271) (lf 774708756708950046) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025301) (lf 9371810764144247308312) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272217) (lf 9371954912317672259668) (lf 15101272217) (lf 15101272217)) (node (lf 2089087) (lf 135249057988616) (lf 2089087) (lf 2089087))) (node (node (lf 117110136283269) (lf 1144021519413788718) (lf 117110136283269) (lf 117110136283269)) (node (lf 1400987) (lf 7822320292945868685340) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 85221681266702) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 118757322850326) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3285391) (lf 972886377069412422) (lf 1335431)) (node (lf 87421510402190) (lf 100065222246416) (lf 87421510402190) (lf 87421510402190)) (node (lf 13490512007) (lf 123157516910646) (lf 13490512007) (lf 13490512007)) (node (lf 16175177963) (lf 1044925283906158628) (lf 16175177963) (lf 16175177963))) (node (node (lf 7379382255801213173892) (lf 774702703288090648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468903) (lf 7084261376612771282968) (lf 3154468903) (lf 3154468903)) (node (lf 1990867) (lf 8265042160611307880494) (lf 1990867) (lf 1990867)) (node (lf 69826975260727) (lf 1130538759688732742) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 44531361898509) (lf 131952335372318) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 7379409283991684235292) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587)) (node (lf 17248821441) (lf 140746615816200) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893331) (lf 1144014371850010678) (lf 10268893331) (lf 10268893331)) (node (lf 12953559213) (lf 123155906297886) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 1130504671472320532) (lf 7047258149) (lf 7047258149)) (node (lf 3211577) (lf 11140726822) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 6715398548333900709904) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 6715398563727063498796) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 137999850012710) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 24740957921293) (lf 1143997876692082712) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461201) (lf 6420241640352802766872) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771141) (lf 7822320306140008218676) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 1071975468972752984) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422740499) (lf 13423370312) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813337) (lf 6641602571436743295004) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810589) (lf 698136016963354636) (lf 1810589) (lf 1810589)) (node (lf 3293449) (lf 140746884251660) (lf 3293449) (lf 3293449))) (node (node (lf 31337759301653) (lf 131955623100451) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523341855) (lf 9371729702649489375262) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 747682760361295894) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 135253084520516) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 702640711203520528) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 8264961079325340647440) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 7822239236948668891180) (lf 128107668906183) (lf 128107668906183)) (node (lf 141303419363565) (lf 138001057972280) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10537246853) (lf 864776894858919964) (lf 10537246853) (lf 10537246853)) (node (lf 1482805) (lf 7084360455804573614104) (lf 1482805) (lf 1482805)) (node (lf 16577618071) (lf 9371900852629469298742) (lf 16577618071) (lf 16577618071)) (node (lf 17248887001) (lf 1152999579059339272) (lf 17248887001) (lf 17248887001))) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499739) (lf 7084360458003596869660) (lf 499739) (lf 499739)) (node (lf 17181712600) (lf 972862741059141644) (lf 17181712600) (lf 17181712600)) (node (lf 3375389) (lf 107762072190996) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 6420151563962208682000) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922748) (lf 9371810767442782191646) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257831) (lf 13154607172) (lf 15638257831) (lf 15638257831)) (node (lf 3178841) (lf 130856380121176) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 7969822193439333613606) (lf 155659)) (node (lf 846763051944411276) (lf 6420178585559972954128) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369674949) (lf 123156980039726) (lf 15369674949) (lf 15369674949)) (node (lf 16175145161) (lf 2097307) (lf 16175145161) (lf 16175145161))) (node (node (lf 9739988966106397196292) (lf 1008885487811190800) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315234853) (lf 6715317487938654404632) (lf 7315234853) (lf 7315234853)) (node (lf 129757137633420) (lf 7084369475098456277038) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852564533) (lf 140750642962500) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745239183) (lf 878297595452440606) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759972) (lf 8265096191712208519192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622493337) (lf 698136016694919176) (lf 123709622493337) (lf 123709622493337)) (node (lf 14093884494345342271550) (lf 1153012773199069192) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7822230218758660702340) (lf 900818886352986164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 1080980469271134236) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1130531059349127182) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 7305658333195195957270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3195253) (lf 1153040265150922822) (lf 1597579)) (node (lf 1335331) (lf 123154966773776) (lf 1335331) (lf 1335331)) (node (lf 1630343) (lf 123158187999296) (lf 1630343) (lf 1630343)) (node (lf 132507057823917) (lf 1130534359360454692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900803498022609028) (lf 810737553325326360) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449468967) (lf 1080950782188306456) (lf 7449468967) (lf 7449468967)) (node (lf 64327135158293) (lf 1080980470479093806) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684411689229664310) (lf 127553751547984) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 1140957193) (lf 1144021518340046878) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 9371657643955939688476) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1130522262853320712) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 1153052355618258952) (lf 3227907) (lf 3227907))) (node (node (lf 10268893319) (lf 954868679756505152) (lf 10268893319) (lf 10268893319)) (node (lf 12684992669) (lf 6641602572536254922782) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 1130512368053829652) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 108863999754296) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 8264925050528321617936) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 8264925065921484406828) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114734831) (lf 1130531060959739942) (lf 17114734831) (lf 17114734831))) (node (node (lf 95117487743115) (lf 10940022812) (lf 95117487743115) (lf 95117487743115)) (node (lf 3691421747) (lf 7379472332187444281368) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 1080980470881746996) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 140754334449752) (lf 16577896681) (lf 16577896681))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937314840) (lf 7822194192156302082076) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843297) (lf 10403020812) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 9530114062) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846103) (lf 1144030862041055267) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114341567) (lf 8264952079822667284510) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 1130512368188047382) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 127556637229126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617434119) (lf 9664225296) (lf 2617434119) (lf 2617434119)) (node (lf 1035923583015338118) (lf 8265006115321614434320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 7822284272944942678060) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153054011731837160) (lf 1130534360702631992) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 954848888546943004) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1080962876816392216) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254427451542) (lf 8265042170506912530496) (lf 135254427451542) (lf 135254427451542)) (node (lf 1153056760913527000) (lf 6124994647185017716744) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 99516339626131) (lf 819750800632234030) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 1080962877084827676) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 1130534357749841932) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 127553281785876) (lf 3522845) (lf 3522845))) (node (node (lf 972861642219094152) (lf 7822104113566684741648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 8265096195010743402526) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 16845946950) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 135255500439656) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 140749837041720) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 7379409277394614468624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 105565196386356) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 828752501791981604) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205143287027277830) (lf 131954482741264) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 8264843990133075312664) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973531790) (lf 1080963977804431406) (lf 15973531790) (lf 15973531790)) (node (lf 16443662517) (lf 972886377069330459) (lf 16443662517) (lf 16443662517))) (node (node (lf 96217938911367) (lf 819741998096760862) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 9371954879332323426328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 738675560167014408) (lf 15101272265) (lf 15101272265)) (node (lf 1153061709118554302) (lf 8560172030501967134728) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 17044108140563) (lf 131953475477556) (lf 17044108140563) (lf 17044108140563)) (node (lf 532541) (lf 1144046257217454108) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 1130538755930636302) (lf 1925283) (lf 1925283)) (node (lf 3211569) (lf 140747555340310) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3162487) (lf 140751984590928) (lf 872488965)) (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 123158724870216) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 140748494503963) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 819738699561877528) (lf 2885804043) (lf 2885804043)) (node (lf 131404458745999) (lf 98966247473176) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 7822239241346715402292) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 138004682096720) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724190736521) (lf 12080021539) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761941) (lf 1071941932593037320) (lf 761941) (lf 761941)) (node (lf 3318163) (lf 101164465455116) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 1144021520621748288) (lf 12282159251) (lf 12282159251)) (node (lf 4362592303) (lf 8264916051025648255006) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 1130522263658627092) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 129754720993336) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682161262724) (lf 7379508356586416799760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333810761) (lf 7084360466799689891884) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203773485231) (lf 1098969578946330662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 783712101566103580) (lf 11610988683) (lf 11610988683)) (node (lf 92487031301390908245950482) (lf 9371720692151699734552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 1144046258828066868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001657) (lf 1130534364192292972) (lf 17249001657) (lf 17249001657))) (node (node (lf 29139004465171) (lf 17046683715) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 6641611578635998052380) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348696) (lf 1130494775330652172) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293455) (lf 1153030365788028942) (lf 3293455) (lf 3293455))) (node (node (lf 48932092846089) (lf 131956429316192) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819226783) (lf 7379517371482252951582) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1098963531296833558) (lf 7449927751) (lf 7449927751)) (node (lf 3457353) (lf 14496235600) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 774698305241579536) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 8265042144118633463824) (lf 3154485291) (lf 3154485291)) (node (lf 972888033719779464) (lf 7822320301741961707564) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140753663525096) (lf 107762542051396) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 25840603750411) (lf 131952335355932) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 7822239225953552613400) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 1080980471687053376) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153056760108089528) (lf 91268592222216) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 99516339658901) (lf 900827139535339566) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056381) (lf 7822239228152575868956) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 698140415144149006) (lf 843843) (lf 843843)) (node (lf 3522847) (lf 17181081620) (lf 3522847) (lf 3522847))) (node (node (lf 972878684850651272) (lf 5829873768000938803216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 95669054717996) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 14496235547) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 135255903092846) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 8781397866791225835556) (lf 90117)) (node (lf 1269907) (lf 7084252365015470014480) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 123156845821996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 197919140266056) (lf 15838961772) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 13355835527) (lf 819744752043212816) (lf 13355835527) (lf 13355835527)) (node (lf 11745452171) (lf 9371900831738748370960) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 9371900847131911159852) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547))) (node (node (lf 96216999387275) (lf 10940039198) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 7822284261949826400280) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777877) (lf 9371900862525073948744) (lf 1777877) (lf 1777877)) (node (lf 208914994659388) (lf 118756383326216) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 99516339626117) (lf 131953072824366) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466539) (lf 8265006121918684200988) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 882790748645785614) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 107762206408726) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597573) (lf 3162479) (lf 140750642348100) (lf 1597573)) (node (lf 10551960982613777399822) (lf 94567664025616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1468229558381068294) (lf 139650057355316) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7315742765) (lf 1130512369127571492) (lf 7315742765) (lf 7315742765))) (node (node (lf 110511187370117) (lf 711652308504789016) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 6420178589958019465240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1745107) (lf 1080969475362652206) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 1071965573368102982) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1187857) (lf 954849988058570782) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 6641539521041959993372) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765570287955020955674) (lf 1130504670667014152) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304358904001) (lf 1153030365385375752) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10256632912558071889926) (lf 900819985864613942) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 499757) (lf 105563719991326) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 1130493676355878932) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 129753378816036) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3309943) (lf 1153055659521900632) (lf 2483134469)) (node (lf 1351717) (lf 1080958478232944656) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 139652204838996) (lf 57729796874311) (lf 57729796874311)) (node (lf 1648386740300070958) (lf 891803996086911014) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 15944059559947) (lf 131951596429336) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 123155503644696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 8265006135112823734324) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 17181139024) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731948680) (lf 12886237248) (lf 9731948680) (lf 9731948680)) (node (lf 9076653868811560468630) (lf 16107405340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1130538755527983112) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 17181016076) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 1144024264971190339) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 10403102742) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 118760409858116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 7084369458605781860368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125765) (lf 9371756731943835041836) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114718383) (lf 1130511270958104632) (lf 17114718383) (lf 17114718383))) (node (node (lf 10537279629) (lf 819744752848519196) (lf 10537279629) (lf 10537279629)) (node (lf 16308953267) (lf 8264925054926368129048) (lf 16308953267) (lf 16308953267)) (node (lf 16577667271) (lf 1080973873946099766) (lf 16577667271) (lf 16577667271)) (node (lf 17248985273) (lf 9076428662987640897544) (lf 17248985273) (lf 17248985273))) (node (node (lf 29139004465157) (lf 864785690951942188) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526425) (lf 8264925057125391384604) (lf 12953526425) (lf 12953526425)) (node (lf 140752589652184) (lf 1130512367516958732) (lf 140752589652184) (lf 140752589652184)) (node (lf 3277079) (lf 90169885884436) (lf 3277079) (lf 3277079))) (node (node (lf 119307280507029) (lf 5829855753602429288464) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115624304824) (lf 7822284265248361283614) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 12349300792) (lf 16040927463) (lf 16040927463)) (node (lf 3260753) (lf 2097232) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 1153030367264423972) (lf 155655)) (node (lf 10478164998020038606868) (lf 9371648630159615164432) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15369576645) (lf 100067235512366) (lf 15369576645) (lf 15369576645)) (node (lf 15638257865) (lf 16846323828) (lf 15638257865) (lf 15638257865))) (node (node (lf 1122313) (lf 954852740864573456) (lf 1122313) (lf 1122313)) (node (lf 7315234859) (lf 6346382606463792283672) (lf 7315234859) (lf 7315234859)) (node (lf 14765555852) (lf 8264952088618760306734) (lf 14765555852) (lf 14765555852)) (node (lf 2007157) (lf 1098986071620747332) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 878296495940796446) (lf 9731956871) (lf 9731956871)) (node (lf 103915996881045) (lf 7822320290746845429784) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777865) (lf 1144046260975550548) (lf 1777865) (lf 1777865)) (node (lf 1720444884563640414) (lf 17180983304) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6641530511650192507012) (lf 819754099167117364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056363) (lf 1080973872201269276) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 137998239399950) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 127553416003606) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3309935) (lf 1044943972181082182) (lf 1597575)) (node (lf 104464276209814) (lf 105562780467216) (lf 104464276209814) (lf 104464276209814)) (node (lf 15503794375) (lf 16107618358) (lf 15503794375) (lf 15503794375)) (node (lf 132507057873069) (lf 1130531060825522212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 900799099506311300) (lf 783709901133471768) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468879) (lf 7379409281792660979736) (lf 3154468879) (lf 3154468879)) (node (lf 1728659) (lf 1080973873409228846) (lf 1728659) (lf 1728659)) (node (lf 69826975162423) (lf 140750776483867) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1140973577) (lf 131951999082526) (lf 1140973577) (lf 1140973577)) (node (lf 93694038668630720082395158) (lf 7822131141761518780444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 1130512367248523272) (lf 2056403) (lf 2056403)) (node (lf 1157564758318907584) (lf 8560262102494514708488) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 87421443301511) (lf 1144014369366499382) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559197) (lf 16107421726) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 882790749048438804) (lf 7852630117) (lf 7852630117)) (node (lf 3277113) (lf 118758396592166) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 7084333429808762830864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 7084333445201925619756) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735783) (lf 972868789379727398) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 80999653353768227677749252) (lf 711654505380560924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362444817) (lf 6641602569237720039448) (lf 4362444817) (lf 4362444817)) (node (lf 119311307415701) (lf 1080973873811882036) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310323383) (lf 1130534362850115672) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 6715389547731715719196) (lf 35737953558553) (lf 35737953558553)) (node (lf 8523620447) (lf 698139315498287116) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 1153040261258608652) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 131955623747668) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575607) (lf 7084360459103108497438) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041038983332) (lf 1130494776001740822) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 17181474884) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543626759) (lf 878287698908119056) (lf 1543626759) (lf 1543626759)) (node (lf 127005338427527) (lf 9371765723749927010320) (lf 127005338427527) (lf 127005338427527)) (node (lf 119310502125705) (lf 8264961094718503436332) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419363561) (lf 972878684984377400) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11610988677) (lf 878307490923020316) (lf 11610988677) (lf 11610988677)) (node (lf 31339638579237) (lf 7379508360984463310872) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577519767) (lf 9371954895824997842998) (lf 16577519767) (lf 16577519767)) (node (lf 17248886969) (lf 666607517010395144) (lf 17248886969) (lf 17248886969))) (node (node (lf 86321931657363) (lf 1144008874291871788) (lf 86321931657363) (lf 86321931657363)) (node (lf 516147) (lf 7379508363183486566428) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1044920335097200652) (lf 843877) (lf 843877)) (node (lf 3391773) (lf 108861583835156) (lf 3391773) (lf 3391773))) (node (node (lf 119307280490633) (lf 6641512492847125954576) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922744) (lf 7822320294045380313118) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 16845930564) (lf 16577847527) (lf 16577847527)) (node (lf 3211609) (lf 134154915053656) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548875) (lf 3178857) (lf 1153030367398641702) (lf 548875)) (node (lf 990878240020267148) (lf 6641539514444890226704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295801989) (lf 16107552814) (lf 14295801989) (lf 14295801989)) (node (lf 1080992019110461640) (lf 2097403) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79791760533807327459983364) (lf 131951059296272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234829) (lf 7084252369413516525592) (lf 7315234829) (lf 7315234829)) (node (lf 16040648847) (lf 7379517380278345973806) (lf 16040648847) (lf 16040648847)) (node (lf 7852433461) (lf 140754334285892) (lf 7852433461) (lf 7852433461))) (node (node (lf 96217938911371) (lf 810737553727979550) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 1080980469002698776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368585) (lf 698139315229851656) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619886) (lf 828737103596027912) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 7822230220957683957892) (lf 954862082686738484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575925) (lf 9371900838335818137628) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515)) (node (lf 3309867) (lf 1153012774138593302) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3228021) (lf 1153051260267364422) (lf 1335443)) (node (lf 303139) (lf 16107307024) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 16107700288) (lf 15503777927) (lf 15503777927)) (node (lf 16175177901) (lf 1098968479434702884) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 810731500307120152) (lf 1138699) (lf 1138699)) (node (lf 7449468943) (lf 9371657641756916432920) (lf 7449468943) (lf 7449468943)) (node (lf 64327403610181) (lf 9371900848231422787630) (lf 64327403610181) (lf 64327403610181)) (node (lf 1684415537855905846) (lf 138004279394384) (lf 1684415537855905846) (lf 1684415537855905846))) (node (node (lf 44531361882121) (lf 11544059948) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 94568469331996) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321749) (lf 1044920334828765192) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 1153055654153191432) (lf 3260675) (lf 3260675))) (node (node (lf 12282175639) (lf 131954281570368) (lf 12282175639) (lf 12282175639)) (node (lf 864795044384964764) (lf 7084324430306089467934) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852564517) (lf 85222083919892) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 12348686392) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 1080959577744588816) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 1080959579623637036) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203907735727) (lf 1130533259983028262) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731940491) (lf 13087506460) (lf 9731940491) (lf 9731940491)) (node (lf 3557187603) (lf 7822194189957278826520) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406084) (lf 9371900851529957670964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896633) (lf 1130533264412213352) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 8264916049926136627228) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018385) (lf 738675560435449868) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 118756785979406) (lf 3162383) (lf 3162383))) (node (node (lf 31337759285257) (lf 1144030862041055299) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 1080962877219045406) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 85222218137622) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 134153707094086) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764917767) (lf 13087408144) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 1080969473349386256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 8265006130714777223212) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507124990184) (lf 1130537659237564472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 17043571204107) (lf 954848888547205148) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 9371756720948718764056) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254427353238) (lf 1080973874617188416) (lf 135254427353238) (lf 135254427353238)) (node (lf 1153056760913526968) (lf 7305586267904576503816) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117108525670547) (lf 864786790262095907) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548467) (lf 9371756723147742019612) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 1098963530625744908) (lf 827427) (lf 827427)) (node (lf 3359007) (lf 129752305074196) (lf 3359007) (lf 3359007))) (node (node (lf 972878684850667668) (lf 8264825971336519286800) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 614467) (lf 1080980469405351966) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 655387) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 17181769832) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1153040264211398712) (lf 1106053)) (node (lf 1302559) (lf 7822131135164449013776) (lf 1302559) (lf 1302559)) (node (lf 1468229558448218178) (lf 109963242962996) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16040960235) (lf 1130504672546062372) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143287027277828) (lf 1143993478645571600) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 846771849111306380) (lf 1080949682676662296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1949838) (lf 9371765740242601426990) (lf 1949838) (lf 1949838)) (node (lf 134706483601589) (lf 1130522267014070342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671480967) (lf 864777994370547742) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 1144046256949018648) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 1130493675550572552) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678910) (lf 1153029265873731592) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 30238650343447) (lf 1144013272338382900) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074925) (lf 94568603549726) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 698140415546802196) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 1153040261929697302) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3211639) (lf 140753058463824) (lf 1409359877)) (node (lf 1351843) (lf 7084324422609508073488) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 16107765832) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324271) (lf 140748495478820) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9597722763) (lf 864774695835664408) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 100065759117336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632900) (lf 8264961099116549947444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 134150821412944) (lf 17114783975) (lf 17114783975))) (node (node (lf 79724123619464) (lf 12080930868) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925158) (lf 105563585773596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 1130534357481406472) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 108861046964236) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488007) (lf 954873077803057219) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592287) (lf 1080958479172468766) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 1130533258775068692) (lf 15638241477) (lf 15638241477)) (node (lf 3473729) (lf 135252279214136) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 7822230214356251344912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 7379508371979579588652) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 1107976778201088038) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 878297595318222876) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282405043) (lf 6641611576436974796824) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 7379562420672666271798) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798361) (lf 1130537662727225452) (lf 16577798361) (lf 16577798361))) (node (node (lf 46731190509587) (lf 17047249022) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416639129) (lf 6715398554930970476572) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457348688) (lf 828747552983023628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277077) (lf 140747018469390) (lf 3277077) (lf 3277077))) (node (node (lf 10330573011789929414664) (lf 1144037459110920259) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325167) (lf 7822239229252087496734) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 11007123492) (lf 7449927719) (lf 7449927719)) (node (lf 3162443) (lf 15570108496) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 878296495001272336) (lf 11208302727) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 1080973871395962896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 1080973873275011116) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990771) (lf 138001863278660) (lf 1990771) (lf 1990771))) (node (node (lf 25840603750407) (lf 131951864864796) (lf 25840603750407) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 8264961083723387158552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287332377) (lf 9371900858127027437632) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153055660596461752) (lf 101164197019656) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 117108525703317) (lf 954858784151683107) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564851) (lf 8264961085922410414108) (lf 1564851) (lf 1564851)) (node (lf 876611) (lf 10403037198) (lf 876611) (lf 876611)) (node (lf 3178789) (lf 828743700665794580) (lf 3178789) (lf 3178789))) (node (node (lf 237595) (lf 85771570872336) (lf 237595) (lf 237595)) (node (lf 1728707) (lf 98967589650476) (lf 1728707) (lf 1728707)) (node (lf 1621353597059760200) (lf 14496784472) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375457) (lf 17181818990) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 1153012775078117412) (lf 286725)) (node (lf 1269899) (lf 7379400270195359711248) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 16107536428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 197919140249672) (lf 16846258284) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 11208417415) (lf 819734301515366416) (lf 11208417415) (lf 11208417415)) (node (lf 15772016811) (lf 1144046256412147728) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 1144046258291195948) (lf 15906414733) (lf 15906414733)) (node (lf 16577880275) (lf 1130531062973005892) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 10603749406) (lf 9731956875) (lf 9731956875)) (node (lf 101716973625493) (lf 8265006119719660945432) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368537) (lf 1144046260170244168) (lf 14564368537) (lf 14564368537)) (node (lf 208914457788476) (lf 127552476479496) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 117108525670533) (lf 1144009973803499566) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466523) (lf 1080969474154692636) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 108861718052886) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138823) (lf 3211631) (lf 8560262135479863541828) (lf 1138823)) (node (lf 105014031999119) (lf 95667175669776) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646791) (lf 109963377180726) (lf 1646791) (lf 1646791)) (node (lf 7315693613) (lf 972867689868099620) (lf 7315693613) (lf 7315693613))) (node (node (lf 110511187435657) (lf 10939990040) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763625100) (lf 6641539518842936737816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309199059) (lf 9371810776238875213870) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 1130534361642156102) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9346855575561) (lf 954849988058832926) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 6715326497336932417564) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 882790748243132424) (lf 1810643) (lf 1810643)) (node (lf 17248952545) (lf 972852292208951304) (lf 17248952545) (lf 17248952545))) (node (node (lf 87421443301523) (lf 954863182198366262) (lf 87421443301523) (lf 87421443301523)) (node (lf 499741) (lf 109961766567966) (lf 499741) (lf 499741)) (node (lf 7852597349) (lf 747682760227078164) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 135250937036836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3342711) (lf 1153056759033544792) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 9371720687753653223440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 16107962464) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735787) (lf 1130512369261789222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 24740957888523) (lf 1143997876691820568) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362461229) (lf 16107372568) (lf 4362461229) (lf 4362461229)) (node (lf 117112149942421) (lf 1080969475765305396) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 17181925456) (lf 2023607) (lf 2023607))) (node (node (lf 9731932296) (lf 13087801408) (lf 9731932296) (lf 9731932296)) (node (lf 1515577) (lf 139648446742556) (lf 1515577) (lf 1515577)) (node (lf 1810645) (lf 140747891343368) (lf 1810645) (lf 1810645)) (node (lf 3211529) (lf 738667310071709708) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 1144024269602144328) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 7822203200455068467230) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 16845553686) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 127556503011396) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 100066497421366) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 7379517363785671557136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 7084369473998944649260) (lf 128106595147973) (lf 128106595147973)) (node (lf 9372026984762366017710) (lf 1130512370469748792) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11611021453) (lf 819740898585133084) (lf 11611021453) (lf 11611021453)) (node (lf 16308920467) (lf 1080959578281459736) (lf 16308920467) (lf 16308920467)) (node (lf 14564253847) (lf 8265096208204882935862) (lf 14564253847) (lf 14564253847)) (node (lf 16443580633) (lf 1152998479547695112) (lf 16443580633) (lf 16443580633))) (node (node (lf 46731190509573) (lf 878307491996762156) (lf 46731190509573) (lf 46731190509573)) (node (lf 864792845495992472) (lf 1080959578549895196) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101296856) (lf 85221547048972) (lf 15101296856) (lf 15101296856)) (node (lf 3326231) (lf 91269397528596) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462601) (lf 83572547584016) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231151800) (lf 8265006123018195828766) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 16845832248) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 127557845188696) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286727) (lf 3228003) (lf 8560262117887677497380) (lf 286727)) (node (lf 10478164998020038606860) (lf 86871082516496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13490495621) (lf 105564793733166) (lf 13490495621) (lf 13490495621)) (node (lf 16175145189) (lf 16510050422) (lf 16175145189) (lf 16175145189))) (node (node (lf 40133315338247) (lf 954842291477438480) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926403964941) (lf 6420169582758764707864) (lf 59926403964941) (lf 59926403964941)) (node (lf 15839297676) (lf 1080962878292787246) (lf 15839297676) (lf 15839297676)) (node (lf 7852679253) (lf 1130537660042870852) (lf 7852679253) (lf 7852679253))) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 1080973871932833816) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564270233) (lf 698134917183275016) (lf 14564270233) (lf 14564270233)) (node (lf 1720444884563509310) (lf 1153011673687425032) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7822122132367603810436) (lf 864790088998453300) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056347) (lf 9371846795140289593372) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 972862741193359374) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 135249997512726) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3482023) (lf 140750776565830) (lf 1204363)) (node (lf 104464276209806) (lf 109960827043856) (lf 104464276209806) (lf 104464276209806)) (node (lf 13490512007) (lf 109964048269376) (lf 13490512007) (lf 13490512007)) (node (lf 15906726061) (lf 1130533259848810532) (lf 15906726061) (lf 15906726061))) (node (node (lf 900803497552822404) (lf 783715955561054232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468971) (lf 7822131139562495524888) (lf 7449468971) (lf 7449468971)) (node (lf 16309182611) (lf 9371846805035894243374) (lf 16309182611) (lf 16309182611)) (node (lf 1684415537856004198) (lf 118757658394704) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 44531361898505) (lf 1144003926154002462) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855638) (lf 8264852999531353325596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 85221278613512) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 1153040260990173192) (lf 3162371) (lf 3162371))) (node (node (lf 100615985504407) (lf 900825483422752832) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058221) (lf 139648580960286) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1130511268542185492) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 135251071254566) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 7379481334988652527632) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 7379481350381815316524) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 1130522264866586662) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 711654507528044572) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 167128854790160) (lf 6715389545532692463640) (lf 167128854790160) (lf 167128854790160)) (node (lf 134705007206597) (lf 9371846808334429126708) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 1130537661385048152) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 14228676692) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 7084324429206577840156) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 1130484879725854732) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 82472901722126) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301641) (lf 131955623100483) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 7379508364282998194206) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 882790749182656534) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 13288210502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617368583) (lf 711647910458277904) (lf 2617368583) (lf 2617368583)) (node (lf 819750800901554310) (lf 7379562399781945344016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147913) (lf 9371765739143089799212) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419347177) (lf 1130522266074546232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11611119757) (lf 900805692213452828) (lf 11611119757) (lf 11611119757)) (node (lf 31339638579221) (lf 7822230218754297856024) (lf 31339638579221) (lf 31339638579221)) (node (lf 135254427451590) (lf 1144046258962284598) (lf 135254427451590) (lf 135254427451590)) (node (lf 17248755897) (lf 1153002877594271752) (lf 17248755897) (lf 17248755897))) (node (node (lf 99516071190675) (lf 1144008871808360492) (lf 99516071190675) (lf 99516071190675)) (node (lf 516123) (lf 7822230220953321111580) (lf 516123) (lf 516123)) (node (lf 876645) (lf 1130531059214909452) (lf 876645) (lf 876645)) (node (lf 3440925) (lf 9932767252) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007049) (lf 7084234350616960499728) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441906360) (lf 1080973872335487006) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911047) (lf 13288128539) (lf 16040911047) (lf 16040911047)) (node (lf 3277145) (lf 135254426697816) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286739) (lf 3211625) (lf 140748629082150) (lf 286739)) (node (lf 990895282651873428) (lf 6715326490739862650896) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15369543813) (lf 139649654702126) (lf 15369543813) (lf 15369543813)) (node (lf 7449976939) (lf 747687708499165220) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205138888510980100) (lf 131952335257616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403915789) (lf 7379400274593406222360) (lf 59926403915789) (lf 59926403915789)) (node (lf 1949894) (lf 7822239238048180518958) (lf 1949894) (lf 1949894)) (node (lf 13724904574675183108148) (lf 108862053679174) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671480971) (lf 810734798842003486) (lf 10671480971) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 9371900836136794882072) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307448473) (lf 10402988040) (lf 119311307448473) (lf 119311307448473)) (node (lf 9445881521099734106302) (lf 882780299124572168) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7822230220957885309060) (lf 1008905279020490804) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362575917) (lf 1080987066340999196) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 828744800177422358) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 1153055658313941062) (lf 7158066364012550996100)) (node (lf 319523) (lf 139647641436176) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 139650862661696) (lf 15503777927) (lf 15503777927)) (node (lf 15906676909) (lf 1130537657895387172) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 819738698689306648) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 94568200896536) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1144046258425413678) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783987) (lf 138004547862608) (lf 17114783987) (lf 17114783987))) (node (node (lf 5435957261) (lf 13087637548) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 95667980976156) (lf 105015642742935) (lf 105015642742935)) (node (lf 794717) (lf 1130531058946473992) (lf 794717) (lf 794717)) (node (lf 3285391) (lf 78074720927756) (lf 3285391) (lf 3285391))) (node (node (lf 100615985488019) (lf 131954280783936) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 7379472335485979164702) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 137998642053140) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 118759604551736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 9371729694952907980816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 9371729710346070769708) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 1071947981182058534) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049483) (lf 878296495806578716) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691405331) (lf 8264916047727113371672) (lf 3691405331) (lf 3691405331)) (node (lf 8117540287063797563540) (lf 1080987067951611956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249001705) (lf 1071984265065775208) (lf 17249001705) (lf 17249001705))) (node (node (lf 7748434236364146507923) (lf 1966243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 1080958479038251036) (lf 101717107974297) (lf 101717107974297)) (node (lf 12986944728738600517712) (lf 1130493675819008012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 135249460641806) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 131956429054048) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819292319) (lf 9371756724247253647390) (lf 12819292319) (lf 12819292319)) (node (lf 7047274535) (lf 137998776270870) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 135253218738246) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 774698303698001936) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 9371810759746200797200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 1080969475228434476) (lf 128107668906121) (lf 128107668906121)) (node (lf 140753663541484) (lf 891820488761327684) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 17043571204103) (lf 954870333855924252) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864357) (lf 7084369463003828371480) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254024700054) (lf 9371846814931498893376) (lf 135254024700054) (lf 135254024700054)) (node (lf 1153056760913395896) (lf 675614716265152520) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 117110136283283) (lf 864786790463569966) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 7084369465202851627036) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 1107970729880502284) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 134150351650836) (lf 3408159) (lf 3408159))) (node (node (lf 7969822186296669536392) (lf 1080947483116503056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 680003) (lf 9371900839435329765406) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1269840) (lf 15503777959) (lf 15503777959)) (node (lf 3490139) (lf 135255768875116) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1153055657374416952) (lf 1138821)) (node (lf 10551816850382935736334) (lf 8264852992934283558928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1468213065706651654) (lf 116560312827956) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 16040943787) (lf 882795697320525860) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122371432583) (lf 1144021517400522768) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763674276) (lf 9371648634557661675544) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15973531790) (lf 7379562416274619760686) (lf 15973531790) (lf 15973531790)) (node (lf 16443547861) (lf 1044943975603830854) (lf 16443547861) (lf 16443547861))) (node (node (lf 11745222791) (lf 900806791724818462) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796951) (lf 86871887822876) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564270233) (lf 747682759421771784) (lf 14564270233) (lf 14564270233)) (node (lf 17249067249) (lf 891787498379329544) (lf 17249067249) (lf 17249067249))) (node (node (lf 30238650327059) (lf 1144013269854871604) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074909) (lf 95668115193886) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 10403086356) (lf 1990819) (lf 1990819)) (node (lf 3195187) (lf 101166076067876) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483101701) (lf 3228023) (lf 140753461166160) (lf 2483101701)) (node (lf 1368227) (lf 7379472327789397770256) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 139651399532616) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291503) (lf 140754334023716) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11476787339) (lf 900803493190197272) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 105563317338136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762089264516544363790356) (lf 1080963978207084596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089207) (lf 138005084799056) (lf 2089207) (lf 2089207))) (node (node (lf 79724123619464) (lf 12080144436) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761885) (lf 1098963530357309448) (lf 761885) (lf 761885)) (node (lf 3416479) (lf 9395896332) (lf 3416479) (lf 3416479))) (node (node (lf 10671546503) (lf 1008916280780783688) (lf 10671546503) (lf 10671546503)) (node (lf 8523358271) (lf 9371720695450234617886) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 1130537656821645332) (lf 15638241445) (lf 15638241445)) (node (lf 3506497) (lf 17181376568) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8264952072126085890064) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 7822230229749414133804) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 140748628738075) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743109) (lf 810733698323603484) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 7084333434206809341976) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 7822284278442500816950) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577798329) (lf 1130538762373087342) (lf 16577798329) (lf 16577798329))) (node (node (lf 29139004497941) (lf 783720904101576748) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288703129) (lf 7084333436405832597532) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457315920) (lf 1130504670935449612) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293461) (lf 1153040261392826382) (lf 3293461) (lf 3293461))) (node (node (lf 10330573028832560971784) (lf 139654083887171) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 17114325151) (lf 1080963976730689566) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 16845668388) (lf 7986798663) (lf 7986798663)) (node (lf 3178833) (lf 15972810832) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 783715955024183312) (lf 13355786375) (lf 13355786375)) (node (lf 11745468587) (lf 9371846788543219826704) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874296258696) (lf 9371846803936382615596) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986913395) (lf 972885277557686299) (lf 7986913395) (lf 7986913395))) (node (node (lf 81604190059559036492267526) (lf 131954482839580) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 1080963976328036376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287234073) (lf 9371954901322555981888) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089211) (lf 107761266884616) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190661) (lf 1008901984982138926) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564843) (lf 9371765730346996776988) (lf 1564843) (lf 1564843)) (node (lf 942147) (lf 16845488142) (lf 942147) (lf 942147)) (node (lf 3195173) (lf 1153030366190682132) (lf 3195173) (lf 3195173))) (node (node (lf 253979) (lf 6346382602065745772560) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 197919140266084) (lf 16846094424) (lf 197919140266084) (lf 197919140266084)) (node (lf 3408225) (lf 135256305746036) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 7969885242734605287460) (lf 548869)) (node (lf 1286173) (lf 7822122127965194256400) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 139649520484396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 15973179502) (lf 16175145191) (lf 16175145191))) (node (node (lf 13355901063) (lf 864770297789153296) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 5829873772398985314328) (lf 1417261) (lf 1417261)) (node (lf 15906611341) (lf 7084360467899201519662) (lf 15906611341) (lf 15906611341)) (node (lf 16309182643) (lf 1130533261996294212) (lf 16309182643) (lf 16309182643))) (node (node (lf 87420906365063) (lf 13087522846) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702591025317) (lf 1080969473886257176) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843417) (lf 1080987070099095636) (lf 1843417) (lf 1843417)) (node (lf 1711431637323710524) (lf 130851011411976) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 117110136348821) (lf 1144009971319988270) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056371) (lf 9371810766343270563868) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1130512367651176462) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 10066984982) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3244399) (lf 1153040265016705092) (lf 1204359)) (node (lf 855771350710796430) (lf 98965710602256) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503794375) (lf 116560447045686) (lf 15503794375) (lf 15503794375)) (node (lf 1639370194860933164) (lf 1130522264732368932) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 684626317392527492) (lf 774708756306296856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 6715326495137909162008) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 7822320302841473335342) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1130537660177088582) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 131951998820382) (lf 1140973581) (lf 1140973581)) (node (lf 65424633258007) (lf 7084261378811794538524) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 1130511267736879112) (lf 2056413) (lf 2056413)) (node (lf 17248952513) (lf 1044909887320621064) (lf 17248952513) (lf 17248952513))) (node (node (lf 100615582834835) (lf 131953610481718) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559221) (lf 116558836432926) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 828747553519894548) (lf 7047258181) (lf 7047258181)) (node (lf 3178809) (lf 17181212708) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 6641611572038928285712) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745223) (lf 139653010145376) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194347) (lf 91269867634726) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 1144003925751349272) (lf 15944059559941) (lf 15944059559941)) (node (lf 3154485265) (lf 139648178307096) (lf 3154485265) (lf 3154485265)) (node (lf 121510599237829) (lf 9371810779537410097204) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204310421687) (lf 1130533263338471512) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1543675923) (lf 13423108168) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 6420241642551826022428) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803997) (lf 140754333794312) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 1153030365653811212) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 1008922871206674499) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 1080959578684112926) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 134153572876356) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 684626312694005776) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 7822239221555506102288) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 7379517379178834346028) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192107241) (lf 101165472284728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293049477) (lf 878301993364799516) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 9371729699350954491928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16577618119) (lf 1080980471015964726) (lf 16577618119) (lf 16577618119)) (node (lf 16443580601) (lf 78074452492296) (lf 16443580601) (lf 16443580601))) (node (node (lf 46732801187861) (lf 954857684640038947) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 9371729701549977747484) (lf 516157) (lf 516157)) (node (lf 17181712604) (lf 137998105182220) (lf 17181712604) (lf 17181712604)) (node (lf 3424537) (lf 101165002326036) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 6346364587667236257808) (lf 119307280507017) (lf 119307280507017)) (node (lf 1153027620231151800) (lf 1080969474288910366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 13153894427) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 129756868477016) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3260771) (lf 1153040262869221412) (lf 548871)) (node (lf 103914386137229) (lf 6346391609265000529936) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571875973) (lf 109962840309806) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241481) (lf 16846340214) (lf 15638241481) (lf 15638241481))) (node (node (lf 40133852274697) (lf 1008895936393117712) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020201997) (lf 6641530511643681980440) (lf 3020201997) (lf 3020201997)) (node (lf 15839494284) (lf 9371756733043346669614) (lf 15839494284) (lf 15839494284)) (node (lf 7852564565) (lf 1107993270875504708) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671497359) (lf 783713201077731358) (lf 10671497359) (lf 10671497359)) (node (lf 6936804533563976614036) (lf 9371846792941266337816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777817) (lf 1130480481410842632) (lf 1777817) (lf 1777817)) (node (lf 1720444884026638398) (lf 7305658325498614562824) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7822230220957885309074) (lf 900818892459933748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150015983770) (lf 8265096193911231774748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 1044920335231418382) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 17181098006) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3178869) (lf 8560262136579375169606) (lf 1335435)) (node (lf 855771350710796430) (lf 116557896908816) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1892551) (lf 116561118134336) (lf 1892551) (lf 1892551)) (node (lf 16175177957) (lf 1071946881670430756) (lf 16175177957) (lf 16175177957))) (node (node (lf 900803498022609030) (lf 783709902542848024) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154436111) (lf 8264852997332330070040) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 8265096203806836424750) (lf 1744981) (lf 1744981)) (node (lf 1684415537856004150) (lf 138003205521488) (lf 1684415537856004150) (lf 1684415537856004150))) (node (node (lf 5435957263) (lf 1144001175226966046) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 1080950782456741916) (lf 101717107859607) (lf 101717107859607)) (node (lf 137453719142554) (lf 137997836746760) (lf 137453719142554) (lf 137453719142554)) (node (lf 3187075) (lf 1153051256106614792) (lf 3187075) (lf 3187075))) (node (node (lf 10671562903) (lf 954868679756480547) (lf 10671562903) (lf 10671562903)) (node (lf 12685058205) (lf 6420241643651337650206) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 891797948303196180) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 17181229094) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 7822203192758487072784) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 7822203208151649861676) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058031) (lf 1044926383417786406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321394720907) (lf 878288799225069596) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 7084324427007554584600) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 8265096207105371308084) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001717) (lf 1130538760896692312) (lf 17249001717) (lf 17249001717))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423445291032) (lf 7379472334386467536924) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8523603999) (lf 698140415009931276) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 101164599672846) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 131955624009812) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575583) (lf 7822230222052832739358) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1130511268676403222) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 118760544075846) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764852231) (lf 10939924496) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652258) (lf 7822284257551779889168) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906181) (lf 7379562415175108132908) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153054011731837160) (lf 1130533261190987832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6346382602072256233604) (lf 900827138327379996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864371) (lf 8264952076524132401176) (lf 64325255864371) (lf 64325255864371)) (node (lf 118761350283414) (lf 7822320312737077985344) (lf 118761350283414) (lf 118761350283414)) (node (lf 15638143161) (lf 82472499068936) (lf 15638143161) (lf 15638143161))) (node (node (lf 117108257235091) (lf 1144021519279570988) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834534455200006170) (lf 8264952078723155656732) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 942181) (lf 1071941932861472780) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 118757188632596) (lf 3490077) (lf 3490077))) (node (node (lf 828746454143238280) (lf 7379382255796850196496) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 9371846796239801221150) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 13288824902) (lf 16040911015) (lf 16040911015)) (node (lf 3293529) (lf 17181638744) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548883) (lf 3228009) (lf 1153040263003439142) (lf 548883)) (node (lf 990895282651873420) (lf 7084261372214724771856) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670170696942895236) (lf 100067638165556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742795) (lf 1130494776941264932) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205143286557491204) (lf 131951059558416) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 7822122132363240767512) (lf 95119232770189) (lf 95119232770189)) (node (lf 1622158) (lf 8264961095818015064110) (lf 1622158) (lf 1622158)) (node (lf 16443662549) (lf 138001997496390) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222795) (lf 819744752982736926) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 1080987066072563736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368537) (lf 16845438984) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118619838) (lf 7969876220142187741192) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1237015) (lf 131953476263988) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 9371954881531346681884) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 1107970730014720014) (lf 1925315) (lf 1925315)) (node (lf 3178801) (lf 1153030366324899862) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1044953867785797712) (lf 1089541)) (node (lf 352291) (lf 6641602564839673528336) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 1080994218402152620) (lf 1130538757407031332) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885787659) (lf 819744752580083736) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 95667712540696) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 7379517383576880857140) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023667) (lf 130852286480464) (lf 2023667) (lf 2023667))) (node (node (lf 5435957257) (lf 11678277678) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 98966515908636) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 1130533257969762312) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 81373255860236) (lf 3293443) (lf 3293443))) (node (node (lf 10671546515) (lf 1144019866924638272) (lf 10671546515) (lf 10671546515)) (node (lf 4362592311) (lf 7822194193255813709854) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 972862741596012564) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 127555697705016) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 7084360451406527102992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 6715425585324827770924) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718443) (lf 1130534359494672422) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537246859) (lf 783715955829489692) (lf 10537246859) (lf 10537246859)) (node (lf 7717969971) (lf 1080958478769815576) (lf 7717969971) (lf 7717969971)) (node (lf 9003002018649834406036) (lf 9371954894725486215220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249001689) (lf 1130534363923857512) (lf 17249001689) (lf 17249001689))) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 9371720694350722990108) (lf 12416639157) (lf 12416639157)) (node (lf 12986944728738600517712) (lf 747682759690207244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 17181032462) (lf 3244303) (lf 3244303))) (node (node (lf 48932092846101) (lf 131956428505155) (lf 48932092846101) (lf 48932092846101)) (node (lf 17114325175) (lf 7084369466302363254814) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 1071941933532561430) (lf 7986864231) (lf 7986864231)) (node (lf 3342663) (lf 17181491270) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9597689991) (lf 774708755769425936) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 7822320286348798918672) (lf 1400875) (lf 1400875)) (node (lf 1044953874296258756) (lf 9371810775139363586092) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140753663541480) (lf 1130512371275055172) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 25840603766799) (lf 1008892084880957468) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 7379517368183718068248) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 8265096213702441074752) (lf 1777753) (lf 1777753)) (node (lf 1108019664322756792) (lf 1153003977105915912) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 86321931657349) (lf 878307492130979886) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548443) (lf 7379517370382741323804) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 1130538755796418572) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 135249863294996) (lf 3490079) (lf 3490079))) (node (node (lf 972878684850667656) (lf 9371630615761105649680) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 1144046257351671838) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 2056272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 17181802604) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 972885277557784644) (lf 1204357)) (node (lf 10551960965571011592206) (lf 1080950781651435536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027736542807803314182) (lf 123157382692916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1126030764565946538) (lf 1130511269615927332) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 110511187370119) (lf 702645109250031640) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062944631225090188) (lf 86871619387416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 7822284274044454305838) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443547829) (lf 1130531063107223622) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745353871) (lf 900806791725080606) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508531) (lf 6346391615862070296604) (lf 65424767508531) (lf 65424767508531)) (node (lf 778333) (lf 1130494775062216712) (lf 778333) (lf 778333)) (node (lf 17249067233) (lf 7969885227341442498568) (lf 17249067233) (lf 17249067233))) (node (node (lf 30238650327047) (lf 864791188308672547) (lf 30238650327047) (lf 30238650327047)) (node (lf 499765) (lf 98966650126366) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 16845537300) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277107) (lf 11006509092) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 140753863868496) (lf 4630585349)) (node (lf 1400995) (lf 7822194185559232315408) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 123159530176596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627318318) (lf 1130504672680280102) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 765696608578928779) (lf 954846689523949592) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1071952929991475342) (lf 109961363914776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632852) (lf 7379562419573154644020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 135250333057104) (lf 17114783927) (lf 17114783927))) (node (node (lf 79724123619464) (lf 12215148598) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 116558702215196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130537656016338952) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 118756651761676) (lf 3514795) (lf 3514795))) (node (node (lf 12282224791) (lf 131954817695811) (lf 12282224791) (lf 12282224791)) (node (lf 4228309039) (lf 6715398556030482104350) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 1130538756333289492) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 108864805060676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1080962876279521296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745161) (lf 8264952087519248678956) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452463) (lf 140748629696550) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9731940485) (lf 810733699330375708) (lf 9731940485) (lf 9731940485)) (node (lf 16308936883) (lf 7379481339386699038744) (lf 16308936883) (lf 16308936883)) (node (lf 14564352199) (lf 9371810780636921724982) (lf 14564352199) (lf 14564352199)) (node (lf 17248985321) (lf 1130538762775740532) (lf 17248985321) (lf 17248985321))) (node (node (lf 46731190542357) (lf 878297596391964716) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 7379481341585722294300) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401323098192) (lf 882790748511567884) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162391) (lf 82473304375316) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 139654084452478) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 9371765731446508404766) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 11141341222) (lf 7986798631) (lf 7986798631)) (node (lf 3211601) (lf 16375513168) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 878297594512916496) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 8265096187314162008080) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296242312) (lf 8265096202707324796972) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852679219) (lf 972885282054144068) (lf 7852679219) (lf 7852679219))) (node (node (lf 9961448974183116652550) (lf 1144000075715338268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740197) (lf 9371765728147973521432) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205720621080) (lf 1144046259633373248) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2056435) (lf 108860778528776) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235077) (lf 131953072652323) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564827) (lf 7379562406379015110684) (lf 1564827) (lf 1564827)) (node (lf 548899) (lf 738675560569667598) (lf 548899) (lf 548899)) (node (lf 3227941) (lf 1153040261795479572) (lf 3227941) (lf 3227941))) (node (node (lf 1286299) (lf 6641530507245635469328) (lf 1286299) (lf 1286299)) (node (lf 11953940565910847266882) (lf 109962706092076) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1621353597059760200) (lf 15570526312) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440993) (lf 17181868148) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p34150 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119430951ab8f6a21126cac84b10161602139c23d04e51f266ca87c8a3531ac44178839909220e28a1c7cf2279026e11a80670bbe450a04cc0990002026a198c33104e5469e1f7803f0809466e1fb919aa34b178489251a38ed61dd2897c285071d1ace24981428d5f44bc3e2420f841e064a2bbc6b30aee1aba8d0c03f2311466e02e919aa33f08d42f08262a33b17a43ae519b88de105a89bc235039a0c8489b8098a3330abc13051978e9646563da87d72279464e174834ea2ef0f741f6481b90361e4287dc32105ee43ec8bb51918ff21e3a8c7c5950cc94636270852ea3170ac4130518987de16c42598404909f0fe4233884ea30f14148c2c4a309e1460e25a8404a3030714056517f8b8a132488b505f87ee417a40dc7b5103617f27a2c03d00723d12210c5dd084145f68b080691032025c3a4c7f90e910d060f3807901590cfe19f837b068143fe11990fea2ef08d48bb517b846a0c8c13191290c051d5e41f8756a2f3007c00d81c2a2ef175403882628ec720a43b1431988ea02ba18ac31906e60c528bac1fd0a960f24386904f044145ce21284eca14302248505171835e13c28b7c17b0a8e135a8b6c6510e2542a61ed90a8a2d70e641d18c588e2b1afc38a51698476015c12a51678296062a8b2c51922c71c942b45067805a035c83351618ba618028afc5c904b54576262852ea2b702ec0775159822a00d28abc639092909d61ea83d904e945561e983388b0b160c2c286648457080487b822aa2a71ed440d51518b8242428a7c5d5229b01d4397c6010e5e204a8a5c7270cf1452605d8120a0ef080483b852e8f670dbc3e087b2908f217c3d2c8470f4908b61ec822c842f07fc10b5147894a1a22418c84b1061451611f827f006944960349124a2870c8c1315141879a0f8a3e6c7430e5f1cbc3e6841ea27f00a42cf513d8bc2107e1f8841e906b20a441a513b85b60e3a89cc23d0bde167a89bc263226b41743a142718bde01ec138513380ee02f2771c135026e3b8a898c0950efb1df4897c84b0e8944b640b879b907e1e6a895c5ff04c244a682e8812a24f21243cb512587e2107c04a91238f9a21243a1512188ba110c695511f84fa0aea88ece7305e636f288dc077092d446625d88530fcf211c3f3511787ee11c4427c053082d1a162cf86ff0d0a14ba39ec84f0e7a1ff42ac5115872e0f82201c3ef0805444e2e8841b87e2106a888c8490f99443e294848aa21b0c8c612424984660922885c0790151442603b910780fa125a880c6ff220144161f785a7089e100a881c7510efd4406341852ea1ff0bcc2d48047049543f62d384530c0143ee1a7878710921e9a05ec27d017a048287cd0f9026a049c7a850f99e6a04bc79e50f782960632117c1af045d43d61ee8718a0c30f5483050f38a8a102424550f18dfa1b3438b50ef83fa0f040cd8220a1db184433c50eb900620143de43ed840208aa0cac1fb0ab212dc105418f831e007c0ca43eb847601442e3830704b102c61f6837107d502be058801b015d43a62ad90e78e1e439642c87fa8ecf211c3b350e387b61c6a870c5a90491437e11e82708ebb08f43ae50dd847a17d4138475d865e09ca38ac3d70e291ce639c875c899b0cf427882db0946064a261c4c3099a14ba86dc23d0bd209c286cc2e3071d435e2a2848ea1ab1a8437b50d385b60cea868c05d03211fb686287a88e6b1cd43f684fe8e371bf438d47ab90521eaa136c23d04d9433e1fb823b00be00d2866c4a30a5d432e2a2852e904721244114d958e7220da6c9cd951b2614ba864d0c51029431e3fc87c8a18b212c3be414d829a0e3a3c2c05b061a064239dc73b0f0902fe10280bea16720a43f647418ef2156c3a088068ee742cc3b950c38c720b02860c7fb0ab542fe37e82750bde17cc38d50bd8be609ca85dc23d04e905460a881c2a173052c0e150b7823e0b0285ac3b1042942ce42d87faa16306140b9803482df05bc0bf8034a15f09f416042158a8e0852856c54509a942ae2498fcc845b080408f822ca13707fc84d50a98dfa198c38c50a7847a17d413a4751907e1d423e3c1690f8e1d6e414875a903f20fc40f50a58a82122a851c84b0f8942862fa8272a13f1dac3fe509da0aa1ff284dc5490756085a006c00f001a00042da8403049642663e487f90f05425e27f87eb8f8a212c3f5476f8a921dba3d0c7a1108e1db238ac6fd0e29425600780010b4e100c30090938f8a212c40a50918c3618da847c7a1108e214a846c27d0579422e39f8854a1130304310907a97b30f245ec50878312104c26e508590b22132841c3a907c542061ae904ca0ff03a410b507d847e09041c7507b84fa0a82834d06907c141e63dc876b90a21daa83bc153045541d61fd852ea0e703ac12682a2a0e3055c34584d6a0df0b6c836c27d075a0e3a835c1fb0a7a082a834d0550f71419e10b8213075e0642832c53d0e05418e0c081f8a0c308040d6822aa0bf171420b505d90921e1a3dfc7410f7d202639788090b01416e0a58034a0b3080411650578946135a82ac851109d414e3db905190b61dca827c8610eef20143bb485990b62162826c3a707c5412e1d6829c8edf07fc07683b1042d1cfe39f876e842b07fc0bd8214a09307fc10a455f83f614dc1cb820a8abb07f42a683bb0441147e2af851f0ab9411e30f83890a5d) (ReplayFast.packedGroup 6 0x49fe03c80aaa4fb16d41249099080949ee2f485bd24f309cc86f825920de095a93bc5c904b149d60cc872c93cf0b144f352738b92095a39ad2530e6a1f4a938c053015549be862824aa4db01f423680aa8eb71d6c3c0526b80a611cc055526982f2499e1d785492091499602585a924c717fc40a90a3080549862ea917a8323012c202824b095e0642894c5d52251497e2f08075056242fa8aec04922b949762fa811121bd496e3198672a4b3174c2219257883e49043e85255856e17bc85d5087856e421a8e6d1cd245d494e039841ea4a301148e8524f8ab21e743fe51d189421f7c3ee90a3222247428d8c06f23620acc8a1524d850a167a925c6cf0cd2172a849d0930c0549260aa8034a48f209c159863ea48b106424c5243902e49063f084a0a47f0f3c1f4523d87ae0e3a91dc76b0abd46e603891b8a25344a48de52398aa21caa91bc813246b444489e47eb8fd60ffa919c17502a948c62d28600a45f0114882522d8b621012915c4cb082d48a63d580188e631cc407f5227a0ba097a912c3ab209146561909194a4470b740aa522180f602aa398c7570e61487e25a8a768c0b1de429146038c0a15ac301521d8b82123a90dc4d120bd47de7108e230a5d47468e88402a3e316dc8efc6670c254736849917aa25344a48bd51bd80da47da8bec5d504c145ee2d385fea2bb12d4200500d80de403285fd0bf227944ae6718b0d0692332a870c0cf00691ca639480b0a01b44f42f082af217d401e2a0856690a321448038443201942fe3eb879104c1421e2f790dea0ff1c9c058504787ba4162804c75b0031216e1ea905890a3116422090089097072c8de41958a6e0652424c5d522f52106225917c907f1754895482d8b4617fa414c46f23bd204611e90be901f1c04823480d888e47c2402c06323ed200e03391988ae701c42b9442180ea10823fcc07523991fde11990e08feb1514843420b83f6082a10ec1fd0439088e0fe82228fe7152483f42478466091a122c2330489092e119824a841b07ec106420983f608221ffc3ef07fd10061f78400880f0fbc203422183fa088210fc1fd043d099611a826484bf08d412f4261846a0982211c3f108451f06229915c8ef31f043bc47718f821dc23cfc8050f3d1ed640288028e671ed4399474b8f6a1d2a39bc7f90e6d1fbe3fc87ee8fab1fe43ea47598ff21d623ecc82d0fb11e76428879c8f2b21443ca47af90b61eba3d1c85b0f451e4e41487928fe320a442047e1907e1f8216cc84b05b11d3e425874e89032124240472d90921cb22c0c8110b011f6e40785808f6320342c045238fee148a3d7c7f10a451e7e3fa85228f3b1fcc29144818fb612021b7c7b106dd1e563d7836e85b31e7416c47938f3e0b6213dc79304f51cce3ca827a80331ccc00c47318e620062396c72d00311cde39b8018a24f07fc89351b180de46c218cc1ed0631467e03a919e84eb08f413a515f8476457a138c23d04e1451e37f9146a2db1bf48b6513d80ea44f2117c201045d48661e690828ebb02143ae415584060552344c6ff0d111c4e37e87128e2f1bf438b47198dfa1c62137c23d04dd08460ff8210842707fc109421983fe086212dc23b04b5096611d825884af08ec12b461f8e02187a173c24105cd095611d82548453080411442278402089a832c3a520c942f604290bca33b02148ce50f187ae43c287ac6fd21e9429e04490a6a42f069401a50fd88a643f22b6c56d0c7d0a9603c81e50159098e2ea8235240a098a14fc29f06ea0a9290ac6c50ded484e32a8672a423055c0f9520b8a460dbc90587f4a2bb01248ae520f82220502906c05308ed41be1e9906ea41720143d8419185d20642904c07b06611e463da879083d707ac0279206a25708d4158912aa357014c2388340a1fb012487e909322b91d968d58764a40f01ec0565205a252180285ec23d066e42f2901c2a701fd419e2a49066866308f419851838ffa1f9642887e4a2bb0fbc2d39182899f133c8ae440587de1012900c23504c546e611a85d523711f362e987cca3ff049404a51fd8ba6107a850c23d214147ee01d81d5012d47e608b8034a31708d48c550a1865e42828fbc5d5233147d62d385cf0bfd47ce0988094a3e316948b043318be60cc28a9c74b22a617fa8f7d1530e9547b633190e2a3d71abc04b51c383d2470a8f4d1350121202e31f8581104a212c40551e78a8a135a8f2c01101fd478e1de90e98a9643a28f0c6c5239500562eb86150d6220ec422884b0f6a202c3b28581002a068a8efc0530b76477688b85170159476e2d884b90d291d4e4248752904f20fc41351d98f0e0b328ebc1eb2385466e2dd919aa3ab0444057519b8996466a3d6c85b0f5a0dba8ccc2352331474e3da8764a3a315ac20f51cf8e961ed43eb841d87e210728e6c321233d465603a9195233d472e11e90a0a393143c0f951c78d8a0cfa26ec1df0159136626c852509b946568ca8790a38b0ea414d51c3809e02b28e0c6c509e5105e1fb8416a37f107c8a1c0ff0eae1f42893c54704251f163e2884b00ea450a3c3d1270f0d46f602484b5028e10140d187c30ebf21243af51bb864a1ac22b9c5730ad646e61908262a32f465c04b51b78c2a189a8c8c309031d10861f883290842467c8c887d4a36b120c29751b389ce14ba8d8c5d9083d46be2b59124a35b)) (q (ReplayFast.packedGroup 6 0x35cc184818f038a078404b80651a9d344e0ff820102624b9c04a81c5039e01a46899361031e0c246ec4d139b5e42846cd4601a7f6343469086010ba217546a083311a39180602285a7040607fc30090fd102a344c85190c5080a462498084af1a7a3464184805b03254fee2d3820303fe4ff430090fd102a206485190c50e924fec6868d13008a4c0420291891a3212bc69e805b061a064a9fed3fd27ff205430153fd8baa174c1018205214643143e0860310321d249fd8d0d1a5234746899301047a346402d83f900694fee0ec93f981324b9c09b8d64a7ef186c89c53f58ba218029f9c24d05354fc603493ef83b2025a60bc2f30646305a9f6c065038e02429f5c0b5024e03329f4c6e51ae54f9e22e84931d393a4636f8e908d5f100c3578094a7cb1d3c0664e339c761b7c71953e3a18a1e629f0c137026235929efc32f22f14f761018201038a074c0e38e191b8e4f6e19781c2a7b314d49ea53d7a3de02529eac54d27254f4e159812705991e1e15885db00ce0b343c38260a7a3138c19e4d939b260acc1578e549b2714a42968d810562364a9e7ce41055e360a9dec29127794f361fc8496a79714a424753c9a26a02529e3c3bb07c14f162e99124a7874a3c3fb53c1a18a4efe40a85fca77b080c102895f12ba00d296bc5f501124b5a9ddc6290c5e167a9dcc3fb07f213ba9dbc53520d21c129dac6c5037e13c29d9c23f047a0aea9d8c547017614bc1bc8216a75f14dc98953ad881a11fa9d5c1b7037a00d29d4c54b03f614dc3ce53a785060b029d2c3f709114e8e1ea81bf07d94e860d78228a73f06bc1f6539d87aa06ec113539b8a6e4e229ccc5372712427c2ac53978a6e4e2484f855a8c1318242158476a72b03a410c539384464e463b98558a6f714149bd538f90b241441e4936b044618e4078849ca71b128c212850122e613bc9c5c6a7032e45d29c4c3a1019208329c3c54b0a9a2fa29c2c10b27014e0e0bc8314a70310c424e42c38d7a1c5a15fc2c306fa0afa9bfc1a90a1e13c2893c17b224d4d9e1d79366a2db1c7435e916ca6fb1af48f6536d8d9a4db29bdc17b09a94de60d881f68be7038c109426f8be609ba9bbc4ab02a94dd62188496a6e7013c055535b86c64d6a9b8c08104d94dbe8e58498897f12fc429536d83660cf29b5c3c90a9e1c3a9b4c16d02fa00d29b3c17904214d962e18256a653055c9945363879a42028c7c58f231d4d8619780852171430e07890c2a6bf0d7c1f3535d8e4242a29adc3ab07cd4d66071909aa6af1a4c84753558e3a194c38a53538caa4d46088849a897f1f9c25f515584ce4552315c6310c56167a9a7c68b20c91c961de870c8acf1c942b3534d8a36458a394c3630e514c76393931ca6930e7c349870281bb03749a4534b84fa044433183db05814d260688034a68f041405f534585b60c4a9a1c48b2683170420b533f8f3e2152423c32d108e1c3299ec18109ad423e1cf908f0e054cee2f7826ea6732164387533786c60f8a99ac5c304b14cce1d2853d26631884382532f82f20c4a996c3a926114cae25184eea6531a2c18953278e4e4c961b180b08a1314242b2532383020c4a990c0810069155642a87b50aa94c7e31980e505414c761af80b0a6371c841f4531987960d641f3530387b24c0a98bc3c90e1a4c568278222a6270574105508fa11e0bf2988c317261f0e0c14e530d86fa0a72985c18720914c261e683e8a60f0f34160530585a21eb2981c10d20b13e4608682c09e1f016c12a4ef3832e1a9c19e4ef19f223bcc03a80731de13bce7c88f0f00e23bca7c8c06500ce01a47c8519780ce11248cb53018b6a4a8a84bc1d7096a012484b8404a5ff16f40288256a5fb11b40d980aca5f7190c17a87eca5f3018c0958090a5ef074c950877d01314bd602586432132462282dc07f20b54bce09b8098a5e3178413052efa54604c489852ed8ad60982975c749013149560409254a5d300f4098913125a14b9e0988098a5cb1754971c5a90bfd47ae8f59188a45b12e491650878102421a970c5d50c01083e02a820f032641f487052df80ae095a96ec45d0c054b6e2f18612a35b16ec8d652c58b924b1296cc5b305f202443be824aa56f016c95b41918b6a0642107c055041d4b5e2e4805f24f14b5602d830b04aa0ec48b352d380b6171c1868258a457118c91552d18b524a8a967c095259b1d2494552cb8f720f82964c5d3089600f42d492c2a58f16a42e7928f254547fe01c806323fd4b1602f8416a587454c04a52c189be14ba3adc75b04954afe2e7872ea57b16d494252bb80be49ea90dc05d2435462e2ed918aa5730a3c06652b78b7a4ad618282588c870bd495a46418c8215d4321470790ae1c1a95ac5b304954ace1798c1aa56316d420152af8bb200e40999124a55b0b6c19e47ed8fda0d3a3adc75b02d14aae89a8260a553021493d52a7888617fa952c72d0e9b1d34066510b83ce442a951c043051e0922950c04905e6092a94fc47500a20d02946c04b087a4a34125526fa4de205294ec2db07a60cf2896c2cd225a180a94dc58304ad4a661d6907aa52f0394246529583520552949c05100f649ea948c5bd04ad4a3e86288150bfd4a36862881522c14a2e40c8602a513012c2da928505e64a1e3e5873b04954a1625a8404a50748d43bd527d88a649f2940c1df014d) (q (ReplayFast.packedGroup 6 0xdfc10282010242124c15e47df840608144998935006915b620c849486130bd45fd42338ada34b41848e950fbe4f8424a8497046646948438e4684670c242b68e951a5a08cc69993cb0712080c1bb8205087e351473c90cf053534668d28e408fbf080c1028879219e440a2b6c2030a5208142b68d5f1d923462004c439008a128492887df00124f926afc309092a0ddc1c4824305364f2c11983091a6635162db8db68adb4f2c11983091a6616dc1c4820306ee08142b6844508a239d4867829b22ae36dc751456da7c20c242b68d6100d2080c1028d451aa6433c8818d5f1b5f02543a290a3235e100a6a2c069007a21de6f180948adb14a42458d451bb20fdc1bb838904860a6c9f08203040a15b401a814510ed15b61bb838904860a6c01c93e1061207fc02e840d08262d3c63c856d1b5e057c0b380990efa09122b6c03900d215b26ecc233061234cc9e5838906ee14a429692c9053647dc2db92af1bb135161478287279608cc1848d330b6e351495792c91bb338bc6dbc61b1b4f199c31b4d45851e080c29482051d923882699cd6b1a663ac474e93e1040614a41028d451d9238a26a2c069088a00e42b6d1af25dd0c261198dff06124f2c2b686670bea14a48d6848a9a7308f46ec456d8a5215b42454d139a2639fc2288eac9a27115422d8e788f331b1419e456da7960c24232849b0ada4f843cc8d129a3b36dc0ec8da69a274374686c11114591e669e5830906ee0e241028203219e0a6c2b693e107f208f401a805d006e1e646b28d531a96116c6b484e51a9e01940e392d927d11e6624d820504060fe411e803500ba433c01b8377070a1e647cf8db3051e343475681d51a2646741878e6705e628dc56581110366429a689cd0d1d5a07542968dd309e2019496c86d11d7534362728dd300ca071c96c86e51d751e6622d879921b931361bf838509c6139419e47998222081410190cf14460a3c71286e91c7515b62fa91ad0cda3512184c203040a344c6868d2d1a3a04d41848d390562176c88790cf1a32010c14782cd0f321e5c86288230ada0922184cc4d086e0c242f391be989b4f2c1848c4d0a523a0c2454c4d9a26347468683090712080c1bb837f040a0af469c82b1221e433c232829b1a320a3c6264dd98b6e0e14296861b0b3e1b9c36e86889a2714a42458e5f1bb2355c03393e1040608148678d1310f235bc9f5c095226a462a72fcdd91aae35949f0830904060814228845b1abe35a48678d132336139443c8d6f1a96353c0e391e89bb3397c18485e71bb1344e18485e71a264f2a6ecc43707120dfc1028201237e0af46ec849aa7af391c2288e40a3d3019c8f4918aa4eb3adc2288e88a37f47c49e54e5f8a52122c9f0830927960e241018377040a433c232829b1d0646fc0338e5ea37f081410190cf237e397e70a828f18f619b472f51bf807202543a1905d040a080c867918b1c5e0a3c5ff4e838bce344e33391ac861308cc1c4820306ee08146b58d331d62393c09891bf1daa0c2474190cf053638a41478d1314450c268df8ed500ce04c401c8451012a1d143a190a320ba100c2b58803061146fe03381310072080c10282b123161e2c3c7879b0e920b3404a828f08a238a48678e82a36304ec5125103807200fc6af4f4594a629cc6c6c2c5148534a62ec91249a23440c0664879807a00e46a943098926363a119cd8d0612080c1028d25219e08cc6868d191a5a0a3c02192d108861dfc694875109264fac688423386ee0e24102820306123494867829b1b1a080422f845d08964f847568d651e8a3e7c74a8233051e4b44249877b0f0604fc6c484e50e9221e450780b500c6374c93a92f89b1b0c2410182051b1a433c692cd2508ae117473c4d259a5a113c6924d8d861208141008d8d1a1a34e468c8d2d051e4b4409a877f0f364f4c1668d11054e37660a281209b1b080c102845f08ae117422593e11cf23ab46b28f451d6e3e7c74a83f7051e4b443bf87830f361d2416682b11c8e08f427280351ba601749f68db28e5f01a439743099a2a0c249e593e11b1a35a46b28dd92362354c01e91bf1bc749043a34d8d8a5208141018ec91b19375e2728dcc9b1b34549f083091bc64f5c6ed8dd71b194f6e15b8e14a7af14a429691f725d24b1c03380631d46390c8438d84a593080c29482051d93433c2454d8da5d24b1c0318ec9092636326ebd2e9258e018c03284e51bae124c6bc51bf812a01948df51b19bb20fe410182050476170c86780351abe00dc02d8d4b23624fb48dfc4e51a9d46c63a287492146206491691f522f635cc6b785d10baa186c6ba8d570d0244e26ecc203040a35846ec85d300d2433c6af803f23234f5c8bd4de380724f126eccd531ac2371e03492c89a8302540348dee9a7b01d441f4d21816a049c8d84d13892604fa300c06f237d0c261018205061218046868d25219e346496890c527fd18066f4820303fe081486786011aa616a401e8603102a2064862874904964fe417481c5039e07546a78d4b0f8301748b346018c0204c41028203219e4b3401c820304024b9c04a81c503b2073c0338e191b8e4f6c70a4601826200e414792d125d21dfc004875101990c26966860127f6424c01f85a70f8210148c484af1bc60c2409892e7012a0714689806703fe39648c88da49a27344c184c1ff1a96) (ReplayFast.packedGroup 6 0x201473f4421803608cc02b80591c3a01546d58337006e344c2728dcd00ca4b643728e8a866f380c21083371bfe117422b8d4e900b071c6eb473b8476015c01a43379bfe108470183370e7600fc6a7473b88420cdc6a083370e7634746928061010620147234d259a3a0cdc39d8d251c8e019c24988059b1204ac9e488049a4b34742d383fd066e1cec6928d931a7a018c6a88d73825602526a8c7430e92417440c917d1aa134f66c08eb700ce20fa692c08b126a3adc09185cf1c8e019c6924d1d866e1cec2108d1d1af2380c6b98d3d102935e62498d6f8256362268ec73b08420cdc7018d1d0e8a34f68518d6e9a3b0fe4977805500ae169c68e80951a7a124c6b9d1f51d6d34f60318d88866f1cec2108d731a7a016402a80571b0a04dc19b84931af2169c3018d1d8036080440a8819214643143a48405012a026403281c51b1e366c9ef84e51a39363e6d293dc9af3080470e8dab0b523a242e785ff102a2064862874921fe02649f68e61038a4f7c6e6433780b204dc02b805507f2380c19b8e1d1b56360c2d48063012a1d143a490c51032092c2ff82f90ba2173c7458e8f1b1e3a2219bc137220a08043e590a30e96205404a809922f6018c03281c50ba235e46cb833722f136960b0824a9b1f186c34085bf2271361609b84211a7a01546b9873b1b0a025404c806700ca36946e484e503aa392a6c2c4211a7a015c02a8059004235cc39d8749103236146c7874910321d1485183f91c0639046a88da50c3617b4916917b1cb217442df8e5b0d02167a6c7c74910324b926c2ce1d24c2385269ecd730e760fe42108e03040608149778485026e36146c780950e8a1d0c851905d220a3874720823b100a00d40418d3c9b1f080c102806100ce00d411d8e149b0b10846b981370e760fe49778d851c0612143a287492146206488292e51c81361604a8d7580ce377a6b9c4211aaf355c701473b8842380c24a873b1aaf00fc2428de89a83353c701473b9c0607fc1028d571a8235cc09180ef1ade0a1c14c87cb0e763e7a6b9cd41278a3a526b7d3fb1a9d350609b8d6f0e8a35026b7d0a31ade44146f44d6f890a380a6abce030036016402b80df1aae428c9fd8e751a9e38746b5c1371b8d355e6ab87cf23fa37ba6abc205040201a403380631c86361415b81208e771cec3fb4d4f890a39e269ec4851b0510861198d8f236202046ba91ff0842355c7218e55255e391a210c233236202046ba8d8f23fe35ac03f80611bb2175472780391ac2353c2108d6f1a7a44dc2d28d5b0da635ca727c23300c2376404a874320ba45f415885d51bb244947514d6b846601846ec8d6b1c9e3b5401c93ea9aeb08cc8d880811b1e37646ba8eb11d3a35ac727803923493ac66c791b11aea08cc0308dd91d62174c892841f00721f449208d649d63363c11980611bb24ff26bad1911d62112c74a44219ad6353c6ab8d75089610829fece9d1ac23a5401c845d259d4fee2d38402a7f3178440151ffa3fe112c2228eb0a3ff3a7422e8e94a363363c24b4d519c9e39548fa8e4081fb36246e98d651c8e354401c80b5055e03f26a8d1ff1aa1427684e87049b1f08cc04180891bb2022c8d88d8f27f2020c214813f14594fe622e93e79c8e0abc6c451b186fe08cc041838901120aec6ec808b2361480e02b93e6a3cb47940d151dba40643723e4c7c923b54fa60d981f2a7cf170c14c8256a7cb04e411953e38a3215929f0c01b009a08ca9e7c203040a165c2cc80348eb716cc17c875aa7971bbc18940fd81fa1d0a97cc2af039a0c8497c913504bd4c063e292b0a5df080c102823d011200d2964c5b5009644c68988248a51f07fc294820501de01642445251839a02628efc51308f903f611a875320ba098412f80fd0af2067439651d98a9e088a8c8c44527cd349669291911cf146fe75b918b1c8d46be29e83a50e0946b682983e0a1bb022486e5157855e2892863d2d120134f8c1664ec9a3de20b275dc445255d3a0e15891d92315397e2db8e298bc6477a710d00902d1381e0e791969bb308cc6a88127026235ec03b8d149abf012c2da8d5f260136de15789369abf42642014d53a5a216a49474d498886113c73a4759a79a00d2119c52904661d6411e8db69a670fe424a47df86b606cc3cc475984660e241bf87df0eb20af424a83f9040608146998937006934ce2948d5e8eb31d646998d488fbf1d64699837707124b2414d8df504661f7c6a98da68fbf35246ec87df1c2a0ac471747df851e1f7c7038e4f1c82395422792c69c0f0ac47448ed5089e17548e64dd99aae0ac46b74da79bbe0ac47034d49892637ba3acc37707124b2414d8df504664f2c6a487591b26351446b828f1b1e4b443c190c70fbe48bc9e747df80a61f7a6c7cd8f055e393a46bce15055e35fa3accdf51a9204d41bf838905760ddc964829b279607fc6ec858b0b32257446b828f018a38546bf806d093603fc3ac878f1b4e38548de8e289bb308cc2948db78916080c10283f700a600d26a4cd330466080c29482051ac20fe46a480351abf014c2454d499bea0dfc1c482bb1aae352409782af028221f2699c37707124b2414d8df504664f2c2948d330916014c6ed828f0fbd354e9e5861b06ee0e24964829b0b6e369a699c4191aae354c6998d6b1a8a1252699c4431a5b48dc97249358712)))) (q (q (ReplayFast.packedGroup 6 0x21de2a290cc8e77080c102873a900b0be4125477d881211fa19bd20504c1098e190826281fb169c229883e806f00dc68a80fd066e01dc9f247599bd237ec21d8dee866f0cdc68993e1040608143ac837f047a4ecc49b8ddf055e35ea07ed3e11c06080c0ff820510ee10dc68e823301de3464242828701fa08f401a83f9189a1df443940fda7c208140ff8d1d046603bc1438e03090a346443b8437040203f48a48935054e21e42108a7881fb347411993e11c06346443b8437090a08140ff80ef050e0e24101837f05761df407e88d710fa21fc01a40fd90ee10dc70193e11a3a08cc68c8485040a07fc07782870efa03f4101889907f2225401a477d900a10843be4d1d866e344e296807d00f213ba44cc20503fe03bc14384211a2521de9f09109015510862da84208adb16d40258876866f0cdc2b693e100fa11ac44c850f015122662b6833700fa11ac1fc93e125de081410180350466380c24288990272126c6ff80e51a89226611993e1015604e46f4837f07120aec4a38937089e4f9a19bc0371a2a0cdc70193e1223608cc2428d251a3a08cc7018495092e044432a8d19113134961008205092e4f940904d1d9a923a5421e8e78866f0cdc6ff4c4da7ca313424a4d1983fe081414c80ee9a2739d4720900d1b0522660ff820501de0a1c10185290a5a080468980351a32169c21091f71f3e174c953881311321df48a4923527b6125268cc2011cea38742e985a90bfe22644098805246a452472082b70929344e100823d092e452415388790b52108453cce75011a390243cc5290a5a47dc70a808d80ea0232210c04b084121de91682f9250d0cde01b833708ea345219bc3371c0616dc96d8494900b39e40978d828efb3e7c0978d7e8adb00dc68a4511809616d412443379c06199c24a40fd83fe081431980ee806f380c19b80fd086e16dc7148495006e0cdc701838906fe0fe4977856d0466020c15d851109351ad604189348adb03f4701848507f200dc977838904060dfc102856d0106124c9eb9275006a0af415889368adb03f4701848507f200dc97783370bce0e241bf82bb0936186c33386651a261ba4271871681fb03f42b68dee81fb03f401b8e0307f24bbc242880510ee24d40918d751bd20fe49778205040600d411d877d007e02543a1905d2316124c35a487787f200dc977887700ce018c6c0487786fe0fe401b92ef07120aec53c82050406201401a80fd1c06121443b8d831b6e390243bc23b1c0612141fc803725de00fc04a87450e86428c82e877d2562100c46b92ec900b03f419b8e03090a0fe401b92ef07120dfc03080830576144490188048a2300a42f383f90b6e1442402ca790d6a201473c91bf007e4f2235ace2f0d6a3a22402c77d231649043c5477d9c2a390435ac03d0ef903f601b856d0466376435a806100563a549778087010603f235ac233005200ac6ec80371c060cdc2db808b07120dfc40286b50bce4bbc04182bb027e29346c985118c36199c33285110b3d1ad611980611bb215b435a4805a21e08cc0308dd90ada0cdc23286b59ac200e443b456d866e15b401c803b0d6a376488188791a9635948cd92b71ad2356c0ec8de301311ad66ab856d8ada1ad420c8e03066e16dc30d86670c6e1214143829901ca201424b8c4d1a3204dc72393011a9d346603492c91a3131361028201056e02040904a79826e35ba402c0691f3e387409b8dae900700ac89f46b580d23764340c0950e864444034841c8a230dfc1c2852d0d6a1c5c36f86888843100c84c8248806f00dc24a8e03066e006c2888232811b178485f4037803608cc02c83371c060e241bf85e7011a097401b84e309ca11a48f882bd084237d42288de888430e141bf825d0686369c7068dc30652324a01bc0670bce015c02a8059006e00840118e030b6e344c21086811b4236cc09b877d812a1d1485192b08d0301646898067006e1a043a28743214641748c5840300ae380c2da85111c5d1a0604a91fb026e3ab2288c5b70c36199c07586368843344c0338e031b56387473c8e7f100a04dc8fd91e925b21d0c7448e8b20ba186c2cf86811d1e177c40184931b0502366ef808d066e006c119805700aa01640608e0308421df409b85110dd63b0a3bece03066e006c11980c100aa015c0468ddf0842016401b877d14f234740ea80990e8a428c8628c4d1cc24af470c4c4d803608cc02c8057006e313470e922d1c65313662686431d223a2a68ece7f1c4a39ac65bc5b525ed31362da92a094fb29f44f5815f13fd29f60b3816113c129e62968529003608cc02c805509aa179c0118e03071207fc1bf8d3923964374160925d145e27ec0af816713ca0d54513477d803608cc02a8d9c8a2339e46d98f9f1cce4a2475644218bce0ddc1bf838509c6139423491f10dde1c6c24d830f189a03c48538111084204dc6d98f9f1d7e374c73382f3064a32da210c20103fe29f45028a1914b2153c1e4839d04461dd43b5820d041214dc29d815d14f229dc28889ee811b0cdc00d823300ae015402c8421011a0cdc00d823300ae015402c803708a2344c6d98f9f09ca1bbc2da8dd31cce4fb43be92a0811b11446d9808d011e11446898f9f09c613942da8ebf1ba6051c3778e6725420c943bd875f0345108600d823300aa01646d58805084204dc73c480583aa) (ReplayFast.packedGroup 6 0x482a0cc301071d09be287826ea82f055c0fa53b787da4edc82c541585b61afc19d54138a1e07daa08c04d0535503e03f80bca81b093c6a0540b85820aec2f7940980f609caa03c4b70e0542de13e90b69d1718c474550b787b242daa02c6c5037e0cf20c3c547030d500e1eb86cd27cd50062a790eea62f4cec98b53fd81da4f5e2a4848e84df09bc853826d010a13ca05bc76f016d4c5e853937109314c4e38e8718816f311405b913f129e254c5a0839926260ef498b885d0eea1ee41f08345259608045d491d926f74f749b552cb85b64c3c83786ff27ad02de89f80b707324c4c1de937b27de4b2a9f8c3b706960f829f7cac3069630a29f6c3990e054fae366871aa7cf194438d50b78caa42da9f2c6a71b2d4f861bd82dd27bf456482c53dd8c724dfa9edd25509294f5e16d906f07a61c0475153c98d42060418a4e9d875a3a7418753c58c2211f29dbc1a522b14ec6319829ea72b109423c481187ba204238cc6510e3102de1b080b6a6ff03c424d537b873247fc98b8b40a6db01dc03f81f0a6c3419c4315349884a1262994d1cb09e535ee1bd83831af5413e82782209de7365c7798220a45b195491653018a4a124205bc0b723fd48b608f849aa457090491540b7a65244fc91680b6a1870ef498040b7877a0e6405b83d304fa2d0498b885d0eea4a345d48d85a6d6430c8ec40b7877a0a9c1cc8b41185202dc98b83e110ba1dd499e8ba90a9e361299ec1af1b054cbe7088e1320dd4ca69898c44a643422c69e5317a0aa1dac29e8d3d0e0a03043109298a627311c87a913ea5e30e0c97851c18a1e0cfc86e91c0a61f0eb4127869f06214c2e31c849aa323153c8c85301909a215c976cd8920cd48b60bc83ad25ed485e308922c8e6706ac90b40b78a7a0eb414387b925da1dac82a8d3d20ca1c1405b85ab0e654be603b80aaa5ef03b410852f18182188415047158e3a1c5270ec68b1c39456608d9158a5df07e493f81f2a2df1414251916e904314f438247338c321ccc4108626a5db1ee43db81fb25cb364c16787aca5b30f1411151f9823a47e2836c20305ba41b2964c53d074a4a9c10552bf8a1a07da08cc60f0d3e1bda089c11902254af6126817d06294ac680a8f9906424062957c18327294a9e8459064a5430eb4318824f05454a3e0b8818300694a360d68d82a50f36cc26c5285a7560fb2408c81101024162327c50b0c9d49d634f860f049e49d293ec08521bd49d631a8eaca4e70e0c1ba838923e149761c183750621044e0898034a49b05b401a524b85be1a223e4c7c91ba54906188831300b6095a4ecc9d513b2167a916c51d0ded438e35e90e2a4570b7401a4d398d3e1bca365c3a30a7a34e475846c78d961b1a90ec171006947fe1658c02a3ef0af48d882c0a3eb14a4947848ea3e341f4926838e98a30b241658c50a39b015c94851bf80ae456a8d0c3b923410cc60408330a36302041394d4b8e3a352a8d0c3b7192d46661fb83f908ed464607b8222a2fb3a7418b517b849e0a7a8afd1ad21dd44fe1648c10a26f04cc785512980f609b217fc2ff071d440e1ee871a830f061c10c465f8cbe167a87dc2ff05451b1e363859e9d7f151475f4da18a8e368287ac71d2151439635f91eca17f0edc83450678f7e0f8276ad06502ae1a2c26c4ec38502187a75fc409091137361d78dcc9d6f060426c4eb18a7a4e22756c40b0b953a8e2cf86c304d20cea74ec383054536563468d948d871ae4361859e9d2b191c326859e9d231adc36093ba9d1f0ebc8244e8b875a093c13e829c9d130a1430f464f884a13ca324c6490c9e167a73fc6d524951cbe21e872e9cf3019c97c482d8baa20b273ac1ff276139ae1cc93b69ccf019c9f74e6188924fc272dc04b24f9396622192be9cab16d49464e4f8ba64a9a725c44f2399391e22791289c87007483348799b6e21e2720c5a527e920162d988049b1b0b246c64e3387ae4db2717c4ab26fd38a6251937a9c4b00ec9f64e218a9e4c5a70ec3af265d38661ce93129c2b01249424e0380da46623c9c2390f250b6611c82d884f708dc13d4733846e1cca240c3f3090137fe0e490fa9b2f153c6cb4d3d874a34f26f1c04b2561377e03a92f09bb314e49a44dd788aa46826e9c049245907860f093609b9b151c9854dc980ba48aa6e1c5d90566185431f47f383fe1fca6dbc3f925dd36ce02f92729b5f017c8af4da58792414442c8da49b570f3c9cf4da58a9e365c11086a7032e13c26d0d049042e02ec8584d9d8a9e213482888590446366e159936a9b2f0f243864d93874a14f43b5905504164ca48324d8f8a72057c1d2820a9b13153c82888591b0b0884192870c9b070f6408f82269b03152c2ac4d7fa43a122a6bdc2dd1a9135e607093669aeb1fec2ac4d6f81c6449a6b4c6bf0679158e2a085629acb02d40208e2097b30f0c5ec4d61821e41626adc5591aaf43943864d5187ba1c5a6a7c6a12679352e32890f49a930af416080bb264135061d6930f062134f629e820c8d77197435d87129a731dc442b87049a4b1af437a4d1d8d7a1c4a626cc4d0935346602e84cf268134562a482169a270e941064c4da29229e60418494926b0f7411348d78b7e4fda397c5d30b4e1cba420c03d0b52210244cc06722f9064685190c5032120a603d882890ff16ec43ec877109d21e62dd8465082e)) (q (ReplayFast.packedGroup 6 0x3cfc7258fd8aa8f551c79e81311e01551e09a81371dc1003600680fcaa8b105c2465543926624dc1628942aa83167ca418030aa7f05b40be91f8aa7b0edc735553b835e1434277542980fe0204a145539a7262832a93c2cb17352ff65128bfcaa432ecc5e082c7142d2ff6606952717f92896a908a24aa6f0e641f055358c664ff2a99c07f00ee07d2a98d3d527260f141e08c90aa5f28345d182c9173934560718d14aa47548c5d1552daa5a2ebc1648a0eaa5b0b141658a10aa5715341dd87738ab61dcc1115529878a4f52a93c2c7145554961658a0caa474e4ca8ccb9d058a2e6a9c9c54d07764e4a514c34b14512896a8c8a24aa430b2c1648bf8aa3f13ec53b446189fa023c24f8460aa3b0b241658ac8aa370e8c6255519858a288aa8bc10f27415456013801b0325527e34b949eaa27039486b551187aa3582a87c10f208d20861ac80b08d8f0e943b590551a7a208406086c6aa1b0f3c6b05169a10a1c12787d1691e1e0842714c5471c5100c6a7680310b3d506e03b941b0151518e4019462aa17039c0bb8210aa130f74161550783ca0fb2a82c051014d200e0168027024100c640180310241540e2498476aa03171435242138a9205dc10952f787624bda10ec19b043953fe10c92d3053546461e39190a9c30574a7054c187a65302a7ec05b0535084e07482129b0706fc6c154fba9ea1a92a7cc3990e0953de254852ea9eb1adc25484eca9e71adc360862aa9e3151c8665449a2b2512401a46858be21a12a6dc27907361e5291fc3ab247d52be848861b29b541ae36285030de93e767ce94af20d553be20a848c85fb0e7417e94ac8547036415154ed805e00a4090468787ae1a1c32b871aa9ab1af4a6a432d86920cb2982c3d10e420b0a363c621053d0efe1df93048d0f167c363865d0e350b9e34384ab05cd53ae2518da4a97f0f341d494bea0a70f248295361877a4d82256c4ad0d113ce679c81351f6553a636b86e10d11539ea6e870ea9cb539409a81371dc953967a481311e51361682888591b09423e349853902c2423a17dc34905f50976835906502ae0972a71c76b295953860b08b8ea11752b48458dd8a9bb0e94a6e54df869a512c70c54dd90ba218ca5a9066a66f0f3c99b42fd82ce0bf2a6dc5830cc9536606c93aaa9af0b8419e54d58a064612178c84d0ed20e7483582f120c9534e1e794d187520fa2a67c3b7077a33aaa66c05503254fae0ab851703e51e863d082088f470f5c9f5432b8bce167a12ec68b20ad08761e087a320a20cac10e825d01e20aeaa5ac3a529691c2e31c86a70e15532e13382baa9930ccc15d54c78b7a0962a62c697228d530e0288258a983414442c8ef307063612a5fc27d211221743ba8d84a3831b140d991c0a97b16f414f54bb8c421232a5cc68b0de9461e0d99186a96f18cc86b54b58ed6415483582f720c952ce32a8674a96317a48d854af85f24192a56c39d0a76059c10553578a7a059c9ab54ab8f7252a61db83e0a1130e9429e876b20aa42226c2c3c91b09529e027818aa11334f48448704a94b36943b454a38ed6082a93bc05f24ed52861e683e485fb1e8417e549f8d3a167a383c53d074a1c1c69e549d80ae0154187465f9fb23c0c0968f528cb3196432f549b8626016c188547b8a9e0f241104d89879236228ecc3c923b147fea3d8051061d1e660cb8798816f47fc05b544d81e2525a8ffc35f23fd414e1f09053280147fea2680b7816e47fa9f7d3ef18615136a269499874e4502a4bc65509355256212811f092d198e331849aa9270a0c06b80bea92316f42dc8314a91f109424b51ffa3fe30c2a46c63901e20afa9b7d36f057d522e28084a32913102485654878b7e18da129c18304a60c529b0d3610e1d521614180bea90708fc11e82bca903099c8aa807f057d51fe25581c2a8fb4dac1e4854f262951ee187946b04ad51e6a27870ea8ef0b6c34f86991d4544be380912ea8eb196c330859ea8e751b48ad5471894614040ddc5450812134a0dac1bb036a00d2a37c54520ad0c9e1e1854f1b2e0c9c110546d80aa015c18a52af8a920ebc95744db8946121426d53df895614ba0edc32503b5487683a93de9d1f37341d781ff0a9249a43f98e43243a3a3aa02c3d528094b7ea3592df061d3bce2a783c920a22164779546b861e171c1894ca1a8d64642628cc51194151ae3bb836ea8d30a343ca54678622170c92054658c42435aa31c07f038551860ba83128e330f4438c50578a06415a650cca1058e31caa2fc51d0c221beaa2ed1490036456aa2dc651220613ac24a54598ca2126aa2bc3cf20b151562a28488a8a71a7c34c8e94a09b0f3c8265451885e1252a27c73f10c14a9e9538eb0a1030f3c84047078ee21c1aa26c0b728991c8e18e87ac8e331c8c38c544d98220b1c601544ba0f20f82a21c53b288551260d58228a88f12ac27a54458a760e5ca21c15f0415510603b807b057550fe89f8c3085330eb41868299043150f61d6824d282150ee1e783e6a87345641145437874a41aa05bc0b718620d7c83f8c44a86b12a435b8699249550ce31594318c3e167a827c3c90a9e413c9b5542f9f5e0c8c7de542d8a1e13caa15c49309e550a616d8338a84f0fb403f9058a84b01340535423a2b2089a05ec0bd22920a82a10c2cf0f29507e2128494a83b01dc053941b803a) (q (ReplayFast.packedGroup 6 0xc624d800d801a19a432a864d0c8e0cc411581890d360bfc6a0824f286a00c217fc69b0cd21b64a2a841100620b7c8a341898e4e1c74198800d0456046c08a84930cd618e435091df061a062429a82fe861b1a8433483ad052e1b64376854528aa10443fa93a51d2a48ac8a3422b8e4e00343348331075a0a5c323864d09261954335822b128a0c34401801b017a00ac03f94531a82093c01882df0626063453c81f7258a53a4256c52509110c3611589450a6a003433583310cd20eb414b86470c9a124c32a86390e3a21cc17f94531a823cfc127915927c23a5425686a70d8655444a4849f061a42aa4a4c535145e28d427c8d5a90e70eb414b847d08f61b5c37083f722fa29949f084ad22b10bfe4398949093e0bfa4a2c00d066219a49fe42ff928a478c4ad429784763bf2115c331001a124c32a866b0cd20d841ab86e30dda421c9e2876f0456200c00d9463031a0a5c988422b875a08ac1be8225053a0a5e9628ef084573cfc100822b26224b142469383052e0bfa778cef127063f0c7f28fd91f9e3c0c80f803f089e474280fcfd9026e3c0a34dc6a30d3600c26bdc65517f929e628e847c94cb11ec1fb840b0b3d0cc600686552af90036006901f066229943198e8b04fa1a8494c92131a8203ac30386d5047615149d294331af6451a532d01f0c66407c53283ad14f1407e198800d0d42407c08e8dcd28e608cc2a2848b091e0fdc281866d21aa3a4443b83812905407e198800d0d4229946e6947300361514245848f07ee19b480f84cb26ca0c5280fd4ed1d224352532c331001a1a845328d3303130eb480f8311062a09040c493e0a03f0eb408d8115047609348ac922b28c1299600686a106623734a39811b022a08046998545091635fc209887724560de49204187875e061a198c727066128ae1e48c148c53117496343318dd6496c37586730c421bb41ab8361001a1a846e683450fea18bc314915b0efa551c532901f047a28ac198501faad613f44f242dd894e0b727f3c457203d3cfe075917d091927bea8f89ee801b00347f38f3f24b60d841d686df0cda1ba495e8d4103ee07e411d807f02da02f469991f89e7f3f9c006811524b60d8436f866d0dd234cc79f8d409fcf003492d952728ce00341d6941f0c0e183436a86df0cda350411d824d237e09f47f38525249634cca195527a8ce0034699925b0236045430386d50dbe19b46a0824d2ab2558aa33c00d0dd6496a9c1d55109fa13e456051bf8c6629e653c80bca12b4a3c8244fdd8e82476279fc23b049a1cccaa44f07872e083277ec23f0539222e4458ba2801b00341b08727283e03c438e8efd0c4219b4ac092690a6a3c1c27b86e128e6551cab24f07a4d20d840fc817d2682456caa38f3f145a13e45174efd86c219cc77e860d0dbe4e0c18a947302fa5512445d5271419222644484f9111520b67ec8f031fca11744164efda58a555c8df848c9df34b1424642ff85d23f647818fe51bfa117417f882c94570fe42fa94350b3d003677c8673001a1c9cabf80f11dfa28acab08f070dee1a6424a956107f210bc9dd4f07892a3c161fc8e909dfb18a431786e1286a34cc24a842f2776550412094669df30034393957f0cda2ff474484950c1a181c1fc94352af20dc4aa04a2b9fb23c0c09b8a2b0a6a54e207ec7f10d610036393941f05d20d141ab86e30dd61bb4339800d23960cc2006c6212ad65614aa38485240603f47ed8f9f1f523f747808fc108be003207ec49f026e3c1c77c8f051dfa176c84a80fcab0b2994ac1c4fd09f227c2ac0c11f17f955fe08f957d8e4e2ff2abdc9ed09f629baabcc6070c1a1b7c336924104820e0ca1855778c4200da94ac4ab252955d6aba8b4d05922d1aabac2cb2ae70b1c5ae5571a58a0c52ab7c5f5277555b65a291d9163951fe2dc85bd06210cc60408331262e13b4279811f28fd55ae7ec8f031fd23eac7f58fe500ce11742d2883e9fcf19b424485bb082d3e865c984fb153920b67f28f031fce3eac7d085a3105a00f49375565aaca152c2ac87fb0ffa414482a91d9141e285c1ca870494ab291452a82c514e945f602f917c9ab7152c6ad8559078e0f0c3fe8d9316b555a660a95291759559e49982cb12855596510939314e9558e1d6811524564c3c189818d095a08ac0c6837d006650caab0c8a509f6252aaafc9e309f6286aaaec54b1ab5556e3718316aab30ebc9158313062208ec94755578a9212229dec399278d376e0cb954a9b4f00dc39d8ddb1b4e4ef210fc54d0e82087aaaac2c5149954f6310867294cb2994a9e8a6ca467037c01a42dd85ba48ca79acf351e7a4e4c1e28c0ca52b0b7494a53918a9a4e4410f5553825604bc780430d9fb6112c780401d9b66135418684d28037007400d8120aaa328b460782c9185954c688183dd09d60fb279fcfe51e7e173c7f4546786e2519aa91c3710e3540a6814903708963c92988c3ad26214936027924d01594926a9895229e7b54645d14f35a7aa548a770cf351dc2554479e41e983d207949245551824a3c02770c129025a3b82aa7c07d2a9b01440554f359ea23cd40998ee6aa9715349c882208607014497c42ff86060bfa91ec6fd05b648f23e4cf6f1fd61f247e1554983e20c140fb426380e2098aa96c17d02da45628bec3ad00b201748be5521aa5a548279fcfe51f86) (ReplayFast.packedGroup 6 0xd1c49d4e3b9c7a38ec43f900a8ac71b542b184411fc54f861748259203147ce01c91f2a79b00f404a53c980ce025284cc6d50dba3ef280ec291048d14fe39f855e880f18343078c3b0daa16ec7e584070daa1b6c306853f0ac5168681884eb23963e6c19090168ac71b5436d8fee8a7f13e42b18c44880f40742dd860d0b7a1b4436d84071882062429f44078daa1b6c36886dd0b7a1684203453f958a14fc27e8c44a03b1834610901d0b7616dca2a501d8c1a42646198c410d261b1461583470daa1b4436e901ca6e754549b953af96262c5c27c8b0ca1331b5436e80b08fd71fac27f503f8a8a134a80ccf9f207e0bd480c504381ca0a7a203d00f2086406c02586432132101a29fcc410a7e128c2695285879e4a129cec3cb06b20f8a9c7c19b0782552a87dc3ad070643ea9c1c3630e4e517a9b4c7fd26771dac82a8d3d235e0304a5d5323a86e468c11053118a960e641de855b0ff61ff4403885920aa1efc392870307c21a9c34583450ded4b1e16d835526454a661008876897f376434984bea52f0e74105524b8102436a924c3c72ab9037e41d86b0801b003406f80e3249544561ab94149cc300f47304e4383fe390a873c3ab2875201602388049e6b0e749d74e89822e52126a4c65b1d110dde1c480370c420ddc1504b01807a3e7a4a4d4831a91212e2a7938e905b0fbc42540df81be4a1c00647c98f9233bc27d8b008f9313f427c8b0281bf003492480de8dc70f0c648416d872e05b206fc00d01be1c9c0a2882d068a1c740a181110dc61bac3e4894921ce13dc79a848508fd3cd63108e6b1e691f26416800d0e4e050c088871d0dd603c40a280c10ce618e488a46e3801a050c088882d0dc60d5c36c86ed0dd64dc4ab586690f914a562938488905b0034416928781ca0512924c10f0285455e8ab89892a5224c28abcf5307920f1c4884d9d87723672416c82d0caa19ac31c80df001a1c74393814502860304078810f092644546e68535250e13dc23e8f16a22b47444a490e70e1e2174430876b0eee34f4ab650e7877a0f1c6064f538a96439c2ac4f35985a13f455e4da7877a0ee41db8c9a9af716ec2328416905b00340a280e30e4e00340a1810b0222043c0788145092a20b406f8d7b0cda1214243847f1b4e14d478b8f349b4f1a8486a84e709a535ee1fc86730c1a1b7c30390db28da35ec6d38257248250d492e831506f2187c43b859f0066063278bcf1709fa13ec61b4f17958213e455f494787f208f4ab749079e2e113c79548d387461c0a416c727001a3d4c88a42ff8742083206fc36122ae19a400691150216041406f82ff07ee4a5a17fc3ad052e4da441640df801a143c17f91570cd64454249847d020a042c08780f10caa1c7439392430a6a4a1c8558947238203bc92480df018200d446983fb294a241a943d1d12ad215643fd938f1e794926006850f22ae19ac88a8535021e1c9c921849308fa041408580f10c8e193432a8669249250d40778947091a0fdc2cf84150069492e0a2800c8663060435093cd0661490e0c086a1250e06228efd44f0abd47462a5854d1759456ea3c820c91a734f44695157801a456c8ab509da13a15628adc0e524b618cc246829f0c22544c962515786c2455c24d8607001a0444306866d0e4e50d4699957906ea187caa1859ea2af0d840068673222a044429a91c1001a044408786210e3a50d46998495085e4eec49f893312ae24dc48183c1074636743824f538222043c07885351ea544560a1800c9ea713dc79a418986c24f220b6d44b041903be0b69294806314d42ac400d806219a432a800d0e4e4ff45fe400d9ea603bc0c4800d0e3a13dc7738fab0a0614d42ac87fd13ca28bc4fd876b1b1d42f62728496a0c703dca944fab8a9615345104f538a1e03ba444c3bb22290c3607b92d881df0c3407780310cd2003424b83ad22b50c36006849706c200344448ee70caa19a4077842521ba3d4c4f785450862123c06c830c9ea73d4c8ab8faa91131bac92d80ee905b0eb414b9453066103be01891d101de20b40fb9063001a3b9c8ef90bd1112125c1fc84eb28a61bda8efd1d1084a11f28e8c00d0cd6126a8dfc5f50b3d45f62a687690ed641443fe9147844604bc2ad4d7b848235ea077c82d001a1c9c01886690cd6195432391470d42373486a8545274a1fd4244841123ea125c24780ef0d09451e773914713de3c0c7ec8fe508ba28f4aaa8a6ca17b3c0c7ec8fe508ba197c7ec8fe51ea3490c3014d7b87060b7ca1849efab0627ba416c7271af61c9c1ab800d1ea11f26174882d1fb23f947818feb1fda0c146d9845d0cfa1f227a8d36f17f93bc685e84ec9dcf554c77381371ea106267788031031200343768497075a19a48adc29707f2514c6a0824f286a3a52198c3ad052e3504189824f06613bc60068497006219ac8ad800d03120eb4334829707f2514c778515b801a125c371800d031200c41d68669052e0fe479f905904520df4a6c82a0a28f10949e24947928e13e44a550ab987a13e4621501f8d3e093c2e54efd8b3e0a04a19477d8a2618443be4ef18dee13ac1144d5b8742082a532c4f914dd256e67a84f919f5252661a8945982a21ce1628c068d870dec1b883108d374cec9ce90de86630b7c74a42ff82f207e2115c067109103be01780ee83130034a2b822d17f9))))) (q (q (q (ReplayFast.packedGroup 6 0x374a194cc370d26306a12dc05b256900b6194883324ee10dc962802d04b613248cd8780906700b412d8df11a2e10fc6f548318a4e122c90184888f031e046958e9708b63a6a3c0c7811a5e11046984781888a112475744c986f2149c1c3852b0d424f2c26b432986523802219cee51a5610f4693432984b600b4132d1211a5e112c74b402d805a01dc12d8496805b014412d8437015a00b41fb858904b210dc1bc838708662aec19486e51d3e3a1421c8eb2805b10dc02880ad06f20e1c01684c90f0249da016c43700a202ac132802d015a096c1bc8387047610cc8eb81ed105e037496f8254905f149c245426580a210dc1c3852b047600d413284c9886e0144056825b0a4e14ac21992771a9e4b12219c43309923a6c21c8eae8993113421d8e96886739dc73d84411d0109961a091d702a9096e1328deb086e099426484331e92014403e80ad2a9e3d1c1fc84190e020e2c1c683790702149c1c3852b047636cc2e492770f56213c79486850bda060498f908d0f02135c1f5825b08b23b2c72688098562304a3c0d17f065113261328f4709923a142c0cf47047617247948e511a9a36ca009c82f106620243a8801301991326132845d08be132411d8e7b0b923ca472487ab0b9a17f4033881320ba10646c544c984ca10dc2648e810f021b8474944c9a4ee4b143508eec886709947a384371a6a349c93b92c5086616943508d3e886708ec1328d270b920fe42938701071a1a146a18f471a6a34bc21b92c5095e1eac2e6927705d2116469884c91a7e19f434a8831277d09961fc87010dfe08ec132859f086609947a4844f08a6115c21b85811a5d36d669d8d1f07160e0415e8f328b0308ec1fc838b070e14ac028954f04ae3abc1a091d702aa00d406e93468653475c0f6831284cb3d24227845707fa10dc1c083870b8e34bc71d8ebd00a201f4056834123ae07b46ea8db51e6239a46ff8e48846b08d433e83290b021e441324f499c023d1e11d85bd06553cce1588c0a9e634f448e54f2fa59a0262794c7010dfe0fe48df4f238a6a4c4278dd1cf012d3c4669784591a613c363ea91fc9e0b17f496e8eec9def169c22b91a69b1746f48c58eb91d2e124c6c54eed8b4a3af2774c5ff23de4f226a6c2870f56019c2f68ed71d6604dc741432b8e021bfc1fc832a903700e401d8d4c8137206c04d408d8e021bf433282a701193b2e74d8e811d9617b43d54ee58896115c73b4ed18b4617f271dce3b1d02113c7574ec59cda111c7324e3b88a6116473d4dfd9bfa11646fb425b87160e0415e838706763b047248e691d720c8c1588c9924b6435412d4d478d8213b255dcabb0886113c73b4abb9d2e10f473d4941928210f42238e8092833a6c2298e768fdb142c27647ab8e021bfc11d83f70b92167a3c6c5ab09660ffa3c0c5a70b4a3a3219bc291049101b603682af066d1b6e03d954c8da31c9c1af94a08cf7169c21e91608bcb0eac10845b38bba1ac22d0c0730845158e2f1866b0c250cde2ea833689bb0e0ca6444079b0243aca544331880e179430943158f721ef414ac76b20aa1ed4123c19520c904ce03c804f09b900be36a86db213200bc123805d00a61b4436e805f0265097e1488bfa826704cc18a825f083213ac0fa86c515722aec80c85a108b63ccc17a8f0c84bf097c198829520610cc6224845b2059097e7968f2908823c8a099c1331e5a075c776413383b2074c7bf402f8db61b54017813304be3c6c796844d1e51097e12f845b08aa408a12fd02708a240e2099c6d50db617942039099005e0cc421b86130ac63cb4768903110f213ac80b8f9b039a04cc19081cd00ce19d42498f5d055e39e412f803d0f1a403c3d59193298d04ce242866720723d2c8208133007247a22b1c437080e1b5436d85e5213200bc19886130ac6116c0ec85b3090a199c8168ec529ca3d2481e8879007247a480a45b3880e426436e86d10daa1794309902d1d8a4f8433a84eb10f2124c7cc92b1202a0d3c7ad80650f4e0abc91345638daa3c8c36a8d4710f23c442758ef700e2101c20b85450bca184c2b184850cce18cc77294e51e624d94741828f1e19158e36a8f11213213ac77b832100e2101c2f286131e5e19d42498ee91e52123c157812f04be1e2c3cd82cd050e0a448e68f0c86630cc422084491e510cc67968295888a40e2017c02f048f1b6c36a8fef1f9611347f1402f880e179421b861321321b7436a84170a8a158c12383310b660a542478f05005e02c480545b38c66544a14ac6d50da240d420385e50c26105c1fb909925fe38ec17a85b31e8e010c2a284af0c861e0441a86950cf60a540c480ad00524eec247429592762fec9dd829520650cc6203841721321b4436a926d244249ac05792f920263d6481a8f4700c201e40e28f9706420cc497f87ec8663426419082350daa3d1c20386d1038a40d419882590fdb38ec02192fa8663071425782e9075a06049638f7d1282051c6b242478ac610dc20384170bca184c36e86d5090a091c71d92ff298e039433a80af25f20cc2123c4370ac6121484c86d10daa490c14380e524da488493580af202640d48198079038a16ac17a8f97048e0c843f65243886e158c921926d25f2125a921d0990dba1b5406980b11fae402e20384170a8a0fdc36886db00fa02b4362905702de490c71ec93f1286) (ReplayFast.packedGroup 6 0x3f5c22b8eff08a63f3c1fc802b00461b847e980ad23ae145c7b584b9129939161fc8fcd1fc6248421d86e91fb137462cd83f907ee361c6e886e91c7e3efc2208fc29c7f113421c8fce9ba30fe41fb8dd11f7e110c7e24dd18872113c7e84d8787f20fdc7e584391fad35de11b82390f291b461d386d093bf37d46fb89cf1fc527660ab943692430fdc7e0459b8b3624824e7c56120e926f61fc89bc93831db43f384bc937b043c24b459b8a16166a4bcc3a707d1166e1fc83f708ee18442cd470b877a0f822cdc70b1aee165c2c885890b362762385c3f712f24da4385497987f60fe4276854b07ee25e2385c3f907f61c2c27683f707f225e623b86110d7a277a385c3f712f226f4385876b20aa3b54a1b49bd87ee0fe423b8611139d25e638583a50ed64154123470b90ba0fec8b9870b283d24861fc8d871aee26f46e889c110ba125431c86510caa27144bc8921078e1c3a6e8c3f72675372e32884949aef15046bb4db78d16055c9644d8789ee361a6dac6fd20e9361e6c383f91aee15044de854b138a125432889c09b0f14f41fb8d770a8226f49b485589aef0fdc9d2848b0c4235c60608d5da64246ba490c54d0a964ee4490945b13892c067cf8b010c8515d670185750c4d35360b0815d167d350e60e8b3702be2ae2092c07b2385024609280909093018c096845d012920c60328830906701a401e9130906300f40e680968f8f12e46e982f70f8d206e1d59308902f0bcc5cf45f18be23f947ec84431f9d20264048f6909663dd2404c4b7096a3f1a3d5c51709b11a160728db28be317c47ed84471f9917c622c84411fa116062d48e4e8833012c202430780be00b46db92d6805b00b46fb422ba4ee1a84962402d906249dc6d9805f06f20e1c0168307045611c48bf84cb062607b405680af00ee03940a0422b90621eac11585f1086908ae20c8307045617e441890d524ed109e1d29069235d1066183802d10621724293852b07d63d2a183c8310b9200b44278495106217240169117109e1eac29585eb09d908ae0168831045611cc700422b805a3d24418927700be4b141838419030208aa20cc379070e1a84189430790624b140168f490b92017c29583eb04b6479c0f6822ba23602b2016c4271062172420c822b04b62024183858110621eac2e6802d1d423a7c6d892030bc617a401d8d631d4a3ccc7224307901220c42e4822b04b649dc1838419084e1eac2e68db3050e0fdc01687010dfe1a147508ea71b62480c2d2803b1ac604dc77485fd1c8a205c40c91390f361d2475282cd27a638941538d871ba20cbc9b84685847620c42e48f291bc220c43d59277101208ec2e48f29026e0fdc2938701071a1a141158307084e173401680671aba02543a488191e0920264188419084e36cc14387ab005a34dc69592031e8e17b46878d351a7604d4749912c8457106441887ab0b920fdc380838d0702149c1c3823b045634ac6918f290d0a17b468f833b0f9b350c1918db48457106441887ab045617d46f8422b826e10644188db3050e1eac11585811d3e39142f180671d063a92115c1370832109c41887ab0b9a00b43e692030456358c7328e4500723754033884905623aa42f58ea4845717e409b88310f5617346d982870b920fdc0168701071a149c11d86850bda08ac40d88091ce23ccc71f48099012180c40c874925ce49440ec8dcb09ca3932404c06710923a0c76e47cd906236cc14387ab1d42394c2f680671d063b6220cc4190e0220c41fb86ff0b9234c441887ab0f9a202409b806910621eac2e6802d24ad202620c8d4d1a691f3601687cd1012347c92f8d3a9013109c016806910124b3409b8095007235c490188329ae3497c6b84809884e394c72b92031d7635623e6c5f9084e20c43d5802d0bd6202403487cd1ca6480c09b881b259d1f3641880690f5617ac2138d5d00d200b409b87cd279135762fc88310b9200b401d881b24063fd46dd884904b639ba3e6c02d0f99206e41885c9005a00e440d825b0455202641887ab0bd649dc0168d1f1a8601d44248d23060e34fc91b8e40884f20c43d585cd0b9200b411d8621084e35746bb8d350b46202469584950bde453468f480987160e0479485ed1a3e19cc69d82bd101135de4188db30c420e2c1bc82a11eb235dc41887ab24ee017c1fb83870a5608ec24b866100ee04e405d8121014e433ca96873302a93d664188db30c420e2c1bc82a1092a35de4188db308ce0394aa74d5d90621eac7a38d4c886b17ac24a44278c4210d4213422b9ada35646bb822b1ab910d641887ab086a3d1c2f68672886b20c43d58d4d106217241fb86ff04763a543394427886a022c41887ab084e16046a6847d1eb1109e2138f59805a30ea213c5f9086a022c41887ab084e11f27a5c25b09ad10d6045862110621eac6d9805f07ee00b4293852b0476123c07280d90a164b1421a8f591e963b9c5164f59906251443d5443590621eac93b843509ca0b748674f4b8bd613d49d5807f0cc20482774c5d5026e3ba2799c2b11ba90d0603e846b09c602b41a081ed06793bb60f680ac9dcb04bc2504ecb80f24a0244cc2b111313a4e15382b121ba347a742c81521464fea6eac13100ce4aac9e44d8b80de47f26a6c5e3092934c689c84949067497c76c47c58c2246623c0c0690076074c04b44c98f8a)) (q (ReplayFast.packedGroup 6 0x3b4c69a8e9f026e16bc22288328d670fe438085c10c6e19a424a457587f200b438085750b82121431b86690d663e7c68d8e231aaa3aec71846b3851e35b46b38d0f1ad6358a2bac02d07ee18a409b85751c5a3b4c6e38ea08aeb18a409b802d052238ac711845780d24962210c1e91ba2384c0168457084218a42ba8e2b05223b4a314c02d1a360a4469b45759c2637440f4845708420fdc09b845d1ea20fde1fb8eb4884300b42ba86291f3e34bc2d4803d0fee431440a85fd0ba21082314c57508ae0fe468b845d026e31ec51e86b30ce515d622b802d1c563acc7698d350b5e04dc01e82490ef61dfc82e881f0f360b3415391b71dae124c6c8857521ba394222bc3f9005a1c0437f85c1090a18dc334894708ae18a47cf8d2f1ace3ae4724813105622622314c38b07020af43c3802d1a3e385c72b86291ab11e1e01685d50f0e20bc68d8e311aaa117415880391ba920be2d4828f1ed2343a3c3cbff17f211741588d3a88af00b47158eb31a6a35b476b8e51026e0a3c3c343f9805a0e2c1bc829b090a00aa1a0c669295d07a66e88e01252a384c01683f91f3e39ec0f48eb90b9e3c1493241e99cf600b47cf87010cd207a4697845706820a1ca438ebd1bc6428c40a8e4108431b64760434188ae00b42108f9e83d320bc1c08f5b03d2162c9d9909109260a1c55d842083d344241c58381070e14ac0268f5b03d2125c15d85f524124284139834109e107a6011804d070e14ac09c80bb03d202a27adc6fd1eb652ba1fcd2951bd60fe4704c02d1bb90fe6709844f1876113c33483f91c113da622e803d1dd13d6e026870107021bf433285ed092e039403b80a92a0e4522782c6ed1c753a4e2d6804b05224f0a6e8c6eb1c25092e02590a3218a1064349824a9b97049c4c44d3385ea306a68cc381070e1a9c19d910c926b053c83b83712091126649a84eb093132861dd83970a6e45f410649c5891e346424549bd80460f4c13e82db20de41b41028377293a00d4a1494ca93730e0c1ba830e93130a3c86349778046034c919496f8046036c87049659f023bec0e38f6692bf35346a1473b8046170c9fb423380461cec11940038c02000c8924953990613ec56c491186aa4a72485c345298124061ad94c091eb14dc6c090eb119d23be91d87fc91d70e4c1a683e091cf0d5c77948db87b23e4246ad39305663d4a467c3970e150d4e1e58352913b0f3484640e181c20a6a43dc3a128850d4e1a992ac90d71c9c30886f88b2f1ba4800453183fa0f24650451b8c2219da21ec7270ce9008e0118d3287f3173c93243f7805a0a447cf402b87163d6a011c0230056254a1f2c51b0b350236086885a804714c404683f907ee008c78285492aae122c3349023205a40ec21e85d324ca480c7cf4023804602346e585970a9614c431c83f70a6a43a42ad8367077a0f0c3fe88eb11ce4154382862128aa23d4393835907c9159e14884208a630fdc2b384892aae14c4011808d1b96240431c83f9137a125c46787c581e251f2298c08d1b96165c298808d0c7221ac24f802311de1f1432a84f71262236a333c3a9266d159e4b28dd1011a199c31986211b9618e41fc83f711aa3a4c43d889d0a6a127c4e284770caa13dc2b3915690f72444430877710ba415404685350e0a0e8c485887b232219544af49118a96023431c936b0e1e0f1c32a891091ab240446a88cf0a6a0e8c8b4936a92cb023431086331ba23da4334923f12de14d44b2870492df023431086331ba23da4334923f1b96213442c897712de26e4162922d131125de04686390a961c3c1de83c70caa25da4b2c399074625927b4c08d1b9618e448088d50a9614d41d186550e0a236c42683c726713d7607880c1027d3d6e016829c9eb30f247a9443d87f20fdc811902d087a40ea7a5c3a1052608322c4c02d07160de414e408d8b1202327a4c10d208d3d1e29a938e9e670f44799486b804621aa799c72126b53c161fb86672aad39be1ed8e6e9dff43ac1f04dcb87f2372a76cc02d24f13ade35085171d6d3b563498f749d270fdc2a480e30915061e07181869ce320247b74e6f8ca60b02732c54901c608626dac3a71b69394e1ee939e8be715242f94d6985b60f5c6b44e459f623bec2258fb69c7f02940fc4defa0f2082a6dac2db06a60c4a6c3c39927e1277e16d835307960ce24e7c3cf26bd253684f851e92630f1c7a949218dfa14ba2cbc023120116464268dd88b13165c2c483f70b22555a47ec7fd11c341546ec475987ae44522d0c54b0e49166e2a085648b231dbc31b4567926203dc4c44561879a447a19bc5af066d150e2e78ed08a53460c25e43fb8bba16821f2c3cb07ca0e9c6ec88e0856f46547dd408d804623f2015c541004600ac29485610ace4f8c01588ef0a8602341fc8df1139e1592046c02b1b6a165c2c883f907f614bc24a84970cca0adc0468de08acf00ac29483fb1c2615a428c88ef0a8614ba2b0c02b0046159c2a1916511dd14a60ff88ef0a524f8a015c3f907ee00ac2cd85610eb237bc21c89de8b370fe46f8843d0872391470045618b3600ac1fd89210ac214ba490c3f91c7e39142f8459b80560fe47eb8d870876277c7f7402b92420fe41fb8deb1f963efc6f48441139e3f0a011c02307ee37447e040238b3637447228023087a3f6a011c59b086e0fe46e88e451fa2) (q (ReplayFast.packedGroup 6 0x3a42454d31a036411419190169a5f195c24d4d2b888a4bca011c02320b5349e01192849a47008c84a4d1f80463bf268dc02324553466011952c9a2f008ca9f4d0f8046493261bc023251d305e011949e836b008c0da4bff80465122399c0230e652fe60118e90967b008ca79468780461a1a55dc023287125260119476928f008ca3a4659804619624a0c0231d1d235e0118e948fef008ca1147cd80464eda397c02323f119ce01191588227008c0894649804647c2315c02324e518a601192ca8b3f008c6d04593804625222bac02327ed149e01188d6897f008c315443380463a8a20cc0230c910e1e01193aa82df008c0b7433980464eea195c0232161083e011820e81bb008c06e43298046451217cc02322710a96011859e806b008c01a42658baa019c2d4803d04ca48041528097069249bc97042a58b52454a132c5d50b524812009c0130d290896096912483db016c93d41e9810a089419a90b8832304dc797409b8322384c36b82f9054a07a419481ed032200b41bc8381070e0cec6f0809b00ee475c1878d9f1bba379460b8e0e81371754016826509260cac22e8e691f3e3b042d4809a86570e1c1c0833b0f9a348a17cc1e903da0644709838b07020e1c36b86e106760aec6f08de5005a0e1c1bc831105f2302c1578d7c85f300b41918e371dbe366417a82af18110a960f481ed0322384c6f08de51a321b5c707425f8a6a152c84e41ed8046064470986e103d20ca412f87010dfe0de41c086fd07c60cac152872b03da0ce489c42a58a0e0642125c539097d07b61948e1303221b5c0f681e906f21b84152802d070e0c442fe881521460be42198c1b1c1637ac3498ef70496346a17cce13065217e40f48379005a0e1c0c886e10622106417c84cb00ba4d0433944198652099460d432b870207a41bc83e3005a0e1c0c88e13065217e438086ff0dfa0cac01186e10dae44e42f79409067a46ac2e586690a0e1caa19cc5f9005a0e2c1bc8669053a172c132857517fd0cae0f48191092a097e1c3838109ca3cc20f6c5d10b9e3b720c8c19103da0ca42fc81e904be1bdc8f08495210e125a12fc023047a1c0437f85c51e5234c20c8c25f0652064474093ff005a0fdc713419184be0ca40f48e13067238242d481911cc639dc2e99161102a204c40c90c522221d2487f92531cc236b46e781331a4d06466f285a925ea064420c872f1d4e0fdc19544198b5234ac8b0881507ef428c6f14191832237c2195c81527ea1b3c7544191a5124bd42d486ff0ba639548b082e9102a204c85191110832494c25781911b7a1b3c35285bf065506466e2814b03be013c0c84339804607b42fa825f047a0ca42fc81e90e020e0437e852b2396437461e93b50d8a2e9437b8da528ee527c4268c1b1bb230da195cdbb1b7e1744749425f865238ec0f4832903da0ce4345802d070e0de4188823d0656389c2c983f71e52170476383f904bd0fde74d84431d5d0cae22384591d2e116419c868b005a0e1c1bc8311047a17e479485c10a4e0fdc7cf8eb906560fe437b8c610d8a1954853452788b218e411e8f290b820ce4345802d070e0de418885f907f20fdc7cf86730656318219cc23d067239b47628e7308a63ca42e28e62867308f419c844708b2114c29386291d7a1fdc7948e968fef17142df8e868a4f1164223823d0a4e008c38086ff12823a9c75285c5227118a619c8447005a173c31489411d4e388c90d8db11da2432487f46298672116411e85279e523af42e28e3a86733b3471d8023005a389c2d4823d0e021bfc2e2921b0b3e36e42e693c121fd07b6194833903da149a2b2d0851b2d149e19481e9005a0ce47098de50a4e389c72685651a321fda293c02d1a2e37846ee81d9108234642d48df11c1e13ac3144339865237f41c081e906f20f8c1c38c2d0a4e04cc19c8c251b8a37841908de48a4f0e640f48e13005a0de41c08527070e0c3c8248c1b167a0be429e868b0d9e4fb419d8857184a1efc417c34729511fde3678ece8c5337841318dc48657164c22c832a8b2739b417a8ecc8acb00b41c38379062239b46998ecc8653380470985650dd20ca2195ce6905ea3af2194ce1303d21fdc36f802d07160de419585bb0b6e0a74295852709a600b42c9882f0c52389c71a8e1f08aa0ca2417c52b0a4e134c739882f065118a631482911d8e3a1c76d845525e918a65ff8bfb05ea3a3422a8ecc8b2700b46918d1b0c520c2469f432b805a0e2c1bc83810ac60cac2c994830c2619b4393829d2a850cae1958563092920be7368e6308aa348a3fbc02d06f20e1c3fb45659c0207a4709802d06f20e1c2b287f78dbe0c422b2ce1303d238043fb86e900f21b7c1bc85270a5615942dd8053082e20bc26b456587020de41f185270dfa1594395866d0911159629385648fef384c4a386d50fed251e3748e1290670d2c829482f83be459c68a80a88fef14ac27842f9805a0be470d8e3505ee368a17cd11d05ea0be46d446b3971a33348458d028b5f2ca45e68457a1162faa210c06727990a9601685a90b4a38d20f6cf1108ba117c75741e98842442470981e90842014c29582a5015a07b436c84f0884307a46e88e13005a10842ba86b30b5e3e7c7158d1b1c4604dc22b45af8b5e099430188151026431488887f7000200f48fe8d2a8f0f174c97145af9d66) (ReplayFast.packedGroup 6 0x225646b8d1e8c530d5c314488f8a2e353a315c38b0c55220e43b8497040a080c2188977006a104c88747b3893e30ea334c4a30a0236b230cd4c10f6d0c3ea608b3485e71edc4754189831236cc75b42a99dfe156214bc0e52761038649980e1075208fc11d829b01da08fc11d83a90536030414b86211aba38c447c40e1914e24cc11f823b01c20a5c14f904b0762250c49d82a9059203946e888d10476223c30c888285533744468823b061d0386453893311c6188411f823b0cd2243407088d11ba20aa44be8d5d01820a6c1d682f312750aa611f823b01c20aa2334c66913020b2444a4669847608fc0708e2d11a20eb449d8619116d0c3e4be82f38c321ecc4b842a9877223441cb81fb0c4208f411d91af084e213442a83450e7e0c3ca1b893b05da0bcc3d682a9055a40143349002921b24dc164886e92130d1483348e3926618cc4d948a7914e24ca463c3db071d229e453895491071ecc44148b79ba227543d989a68c330e5c30c48a7847a08ec31988a681c30ec407048ad915a4f1a3e2c23d047e0af415d86390f8922c66cd91d88493010c6888248846308f411f823091430d6c8e0423187b608c23d9c8d10a6e24ec70f87b31c120eec48147b39c3e24ec45888d1072e08f411d87b31c4e228470588c71c561ee445b48a19c4e140c2518397068a0d6c1f088a11b4a231a3d9d4d507ae065c0d98dfd11420d141dd87b2916f53742d086a7072e08f41f08345296a0cfc3ba81970aba240a458c8d11276422c4a5430f875a0906120823b062236dc18748ad8f6e414442c84da914f195469f4825904a18fa452c34710cb0e6485f87028f6715346f847078c4253e21b5ce1706d6423a348c2d1211d18de1478e5a8b3b1534877458b8a6a4fb228dc3972896511226dd1d9291a4daa149c54d0a6e0f840b687b70182414411180f1027d08c632982bc838708f411f83d909b500de2a5870e805313ec69b402180420d7c01b4021805200841e683d1079e0ed46e88231038625ac4b0890912ba25a41cf82d103fa153c29a8703109a21643d682ad0e1d070e01083cd126e08c401083cf1206070c49d423180420f2c49f41c3805207f41cf8021076a0b4413c87b310ae162c07ec53511a500a62c58021079a0f2c1e883b50b3a0a4c0fe854d0052266c4b589a9130a0e7c13c82d10f2a1dd499290ef118d00ce2a6830c80530a4c2ce802101fa4c941e583cd12e20f3c0148033038622b40cd8f8e81fb162c149854d0b3a14d401083cb079e0ed41188029006618dc386936b0cfa175c31c863b0a361a4499281c30e0e219407e87da8e0f0e7c16881fd047a08ec15882ad200a3e4c3d9819b10ae229c14887048a370a4c2ce858b0a6a00841e5898b132e4c9428d88b1131e13f49c74637852616742c58021079621843bb863713164c94a0088b08c6f21843bb919110ba1dac01083cb0c6e220c99288b726b23cd4471463790c21ddc42e81fd00420ed416894db264a500445342938b3a162c29a8021079a0f2c1e883cf076a08f411d8909122624b448b890d0746152c1688279125218dc42687050c420a4c387885d29b60a4471c463790b21eb438782b11cb9167639389970e4e1a4c4e580210b330e041bf88768b1737444a742938c7219d2010c02106f20fa401085990b161c9c31b823b1c0a37741488932806f0a4c0584021806e0a4c2ce83ab074e4c9449980330042062c11d88d1127622940ae82911ec516761f482938e4e255201bc037052641f226dc10d05750a4e1d583a7126624ec4688021006608ec149818b114a16740ae8f631ee60a3c3838f370a8a1a2c26d42938b32162c11d8363264e18dc7dc8fa305260bd43834d4daaee0e3a2cec58b0b3a1a944a5893b1a9a3b52718c3a90c660a5a716c23f0476039414d4e2b8ed64154a5a8f9c8c330d1c715427b8c3209ea715c6c72955389e1dd83bd1259388e16893569c3f08f412083d5037e1b141a14e1b877a385e7008dd89c1706cc8e34e09873a537a423c4ed09de1a9c0cb88469c03215c3df88ea9bfb08f412086c506750a4e149828f1f450cb6168832c8e770f4c13e82c103fe0ec41c782e105c61cec06a80e7006915d62ba8ef51f2a074c7b045758aea3bac0e68f7a8aeb07240e38f128a4f0b042ba82ba80570b6c4de86ff005a00ac29383109be346b41104def85b645526f5c5390f39379638f900699db0ef41dc8ced1e9232626f0c49f0a3d375608782289ba3141c2cd4da59b4a1eda6e7d37b23b136fe6df82231b8b03c4a474dbf8eee21849b58dbd8c72507a6ddc50b22e5167e82c94270b3d36e625581b709e136c62a585330e7b1cf46ec4dad884a13ba39dc27d0e7536a613e90af0e770aec83d873b0535368e13e80d5022e02fa6d0c36103e5367e1cb8def119d36663b5905504b91f0626b87c109a53646828855c9afb119437b4d73877a35b61c9853d29bd359e3b59055286e41c43814d65877a55726b1c65d0cae0a9204fc0a3013e00d26acc6c5036650b2202c04508091abe01f845100ce1aba6aac0bb00aa008a2c6d05906e2085a219c58d06ae0b6c2c78583086534fe13e908d06e20a7269dc0631ae517b630d85ed0549130e88084c30d4902460318039012104b67f08f55025a3c223b0c149063a0b643b081a29a6f14cc2ac4d35a86e359469e4d33881a)))) (q (q (ReplayFast.packedGroup 6 0x172402f80f11c1a01ec18392031db23f547fa85ef1ff2370c136882b086e3c32001c5c900be03c40318ff11c1a000c784826100f60c1c76c8fd50bde01bc7fc826d086e47f469087d11e82209c9018dc31fe909b636d8685028109860018f0900c63fc4048cfad237a1e3c3ea8091048b17247068e0f10f9000e0318ff11eee04ac06581d3038e3eec7c680031f5a46f43c7874910923f82001c32f2142021413682731faa0a9c2e6844b0005032e065843703223f82065ce0d1c1e137a048cfd512523f82031cf771c1a383c1308f5508de3f540318fad002214447d240639c1e383443f8f090256018c43c851100b23e947a0828f016a476c05a803b0eaa1d5c3a790c50e8e032c122815d012111be7f082611eaa01bc2dd8f77025e176c243843708e611bc7848fed007607548e780928bb709849224225888a0892130cf7704c201fc03b808301023e347848fd51f5a00ec70385da84c309842edc5971fd9121e2b1900084c3383c70682611f4a14442438fd48a23119426fc8772589121e1308fa5090e3c24706894f1f5a3ddc0ea803b232d121e27b8e0d129e3eb402f8e0f10fe11cc05689131faa4b147f0844106c2383c706887f1faa11cc2dd925f1ff2158c158c6a10de909867f08f7700223eb402382b11fda20a478485e904e61b94377831b1ffa3eec13092fa856300447d682b1090e137c9388f0889bf04dc22d8a2c890f3ddc023843708e611947848fd5026e34a415bd0871ff10ac6088924a855f48d47ea426183b2074c7f6919b1eed00467068e0f00223f541308f09056e3f2443f8ff1055e3d542498ff90562121c091813913123d02243c2b71f92098478480111faa014c49f42af84c23c2470780111faa383415b8fc910fe3fc47f082af237a372c097878b1e821e6c24282cd05223fd215bcfe10a223d540088fd5100a14447aa82611e1200447ea85db090e357c7a0804d027249947f8846d056d121e3bd80111faa3834707844d1fda139426f8f8d0a5e01c47418291051e3fd42438f408ef7012c0088fd51c1a383c7f081351e821dec19b8ff5090e1e247fc898b089a4b047f647898a223d5400884931fa91dee2888f5500223f543bd905d0f1220162498ff88f133f840088fd51316462c22680711fda13947c645118a221d460978fe08a230abc7f08e471fe24dfc3a890090a211d4614382911a8a3fd2357c28f024e02d4124426184c23f242da8fe1026e1aba2f0cee91fc1098603380111faa09847f885e1231646f47fc84931ea9178601e8789218a15ae968833708433d042428ff484c300f403385e108423d541578d3b0e8a1d0c862905d066e09847fa856b090a4a8c7a0442180223f542498fe108423fe22f0c0111faa16ec03385e11eaa124c7f08ff9026e116c8c58fed0f1e372427287491eee38947c645e18bc23fb422d8fe08bc300447ea803d09ca3e3473c86ef1f75010e2288fe08023010c0088f09088a3f82008c04300223f2421c8fe08633190c066c6e51ff900460218437132e178402985bb082e12bc18c81231fc211047f6917f23363ff47bb8047100a1dec3bf905d0ea2380c7aa813900ee3d0414780cd002246043ad4319932e16ec021843700a6105c2578fe108823fb4885831922fe466c7c68fbb1ffa3ddc023814703921d6a021c9a700863c224d3cfe1007a266e09b91a4932f3fc46968ff108863f82021c0431a5a3fc24c7d2371c9d010e8068f5500ee010c7a0923502721f0c6f1926b1f91010e92f8ff91abe3f24239928300860cdc72f8ff4856f49b493f8fd5056e0c6427942b7856e3e324c5d25f1faa108478485db024604d47a0804d127e3f24932926d1fe124fe03e84670155108609b8421226a24fa4c2c5cf026e117469492c31faa01948508f8c8d731ae4171833c92e31294865496b83fe128c8da8e28805f1bd401786fa927b128c9da4939807e11548f54799828e0c940e481a28e77014490347119bb22caa015c85b00550aee1de854b29cd00ae1e993b304fa0aec133896b12e203941bb838f07521cec857802b0c7224e45d18c1916764d2c61a904f186a1e6455e83c90a9e065c19e86a70e2221743b594ad286e4fac61747998792153c0ae8799264524e64c2934b07a64ecc13e82bb04ce25ac4b8873b215e18e449c8b450f32413a49cc3d3276609f415d90af0056099c4b5863913160eec18d904f26d63bcc43094dd0ed21edc3bb8939127a34f4a1b88cf23b202d40a3804103920d3c0359228931714f41dd83d3276609f415d826712d642bc0158c231c121f7c563498587a64ecc13e82bb04ce25c439d90af00562c7413e8b9f07a64ecc15d826712d64d2c5d68d730fbe2a7a4c0c29f12fb49dc24649718b121c041e990af04fa0aec37f863505f125ae1e9837305c20b8c06e8da880570eb4015453f82ae14fc42a46bf8e3a145c38a835b0d7e19143258c170de9072e1cb87b70f7241443b5855d0396082a45bc357116d25a62a48d3283db00b40f64961874e273a26ec37b09b91e36226878c92bb019c8f9469ba10e1a6a4a7c02d2575252e01692a8929300b493d493f80ce462a49dc04f1d9524b61ab8d689253110c6c5462b86fa18aa48bc02d2525244e2de94c2921b18b4761425d874a097247cc2012439238e1d894fe916f0f4c4a448a7875e348a34dc5ef0d35) (ReplayFast.packedGroup 6 0x3e942f4940900f600447bb919d1f764bf47ea84390122079c0424091809a000c7e480ad08ea02169448fec80d3000c7e484390ad900e601c8fba80c71b9c7fe4011802200e637590008023000c7e480111e1200e40318fe1025a11440a18a2c80c700e40088f0924963f8402fc0031f92114409b8d0c80733eec706843700723f5423480891fda07b47d280031f924bd47fe803d8dbe400201cc0111e1201a421b80031f92383401e8081210e07b47fc8fa50bb200e420f403d802210dc784806900063f2401f812d0d01004611e807b009e436c15380110266052c49d843708da00d409181031faa02cc7aa806f22861072008c07b21b617a4a0483d31c1a245c7d28f8d253a0cf4008843708da3f5403980031f92107401cc3f70f9d0046027823d00f617a4a0482e1006a0e0c86d83d31c1a383c91080ad230e083c9a340038072000c01e8ff1233600447848473026613ca01ec03d1f4a00e47ea8fe100be1f5440c858080bf00f47d280111e1202447f0843700723f542e9800324a624a47c68f55127604e46a98f40807b000c01e92d31ff900f6048843700723f542e9803d1f1a494c3ea8819246100f62e480111e12024421b80391faa174c001805d1c1a383c0a5807903be433c059803d1f5a029c12b825925aa048c1948301071e0cd40f491291eaa0a9c300403d80223c2404880030296077c01e8ffd0b4a10dc01c914f1fa900f62688784807300447848e0d1c1e21fc23380911fe100467068e0f00be3fc40088fa5007214447ea40398006017c7f880111f4a4adc7dd8e0d00ba00f47c6894b1f5a466c7f681d90476018c7aa8d551e8200e48cb406380223e9402f8ff11c1a000c02e803d1f1a252c7d6919b1fda112495b8fbb03b24fe409592eb0f1d00f6001805f1fe2466c0cb84f300be3fc40088fa51c1a383c28840118006017402f8ff11c1e00447ea887900c50046001805f1fe2466c7f6844900d200f40088f8d039e3c6a008c0111f5a08f4001805f1fe2466c7f68449007a022c02e814b233a02147dd80351cc202cc3a287470e9e1f847f080cb025a1282065c23d1aaa3d0477192b880bf017c7d681911faa024421b808b0006102c7f080cb1f4a049412d8081010a3eec7aa812d1f1a24a489192508197017c7d681911ad63f5202fc2730196017c00140cb812210dc7dd800303c23d040658fad0baa09944ae8fa50e924b4c0f540cb812210dc0c88fd500d24ba47d28125010a3e340e680ca83c3024421b800303c607840c8c0890321078e7dd8fad04ca3e9411d92d31ffa1694131806d1f1a35547aa41e19faa3eec0f08125010a078a0f0cfd503c23fe42e98fa5007a421c7aa82251fc104960c88fd50ba608f404884370006172412d8fbb024a3d0401c8131224904967ea812503c73e340e685d3012210dc2428fe11fea3b246954125800601740a58035048a3fb426581e30249091604580910bf213dc23e41eb903248c47fe41e180d23f8472c8ebb04d906460488fe103d6118c7f685f5086e064411e800300ba07640e78fbb1f1a052c0f0832f006a09d485d8113274d07ae0488fe108c63fb42fa8437000606440ec81cf1f763e340f0832f04ea495482c40918006486c7fe809103d63c241228fa5007a190c862881504c10916001921b01220d142fc92c509961bda0f5c2450006017403d81eb1f4a17249628259030202b20f5c0031c1a383c267800324363ff404882f50b4a01749a08ff5203a000c02e93411fea07ac7f6921b1ffa1dfc86287e1102a20342a18fd51ff2124c7aa8fe108b23b920f5c24503d6000a122cfad0006091426592c504e700447d2424581220d142fc800324361bda048c0031f76024402f8fa4812302447dd41259c8643da048c0111f5a02447848245024a1bb48004125800601747f681251f1a42843ae8583082e13146a34245838a21041ad91cb1fa9049622f81cf157d0246001812500c700447d6405f8b92096a023c9291ea9000e0318ff1048a3f542e980031fda111c20d87d52515000e0018f55012201dc0238fa50b92017c23891dc84e344f47d642458122011c1228fa48123011c7d280031eaa018c7f88f771c1a383c784803b012209c47ea8273086e117c9628fed098e130429742739e123eb40338ff11fc204dc04a874320ba226440242719e1202447d680631fe23ddc01d844b13363f82136c5a3084102460018f55056e018c7f880910e922064130d2dd1fc102460318ff11eee3f8401d845d026e34a471280991faa3e340e990a11f75011e0018f5500c63fc47bb804704c209cc7fa8091102a431496884851e8102467848ff1012209b47ea40919e123fc41388493012109ce78480111f5a3fc40238337218a205413892e30b9e0ada138c45d1fc109b6225878684c33fc42b590c5102a09b413083071fa909867fa8ff109260982136c5a91c1a383c2e08fe11c9e21f47ea40919ff2173c971400380063e940088fad00c63fc47bb804701220a9c1598ff904da3fd41388f09025609ca183c5a90ba617f2139c0631fe2000c7d28f77008e0cdc3c187491a7638946e3845f1f1a3f542728fec84db000c7d280631fe216a424286af1e8102460488f41090a3fd419b82910efe1e6c3a882cc84c3150c7fc40918b521aba001c0631fe23ddc0018001008200ec7a08f090122)) (q (ReplayFast.packedGroup 6 0x1bda01fc4a30a0600fc36291730136011415a8503007e1b148c28333065e128c276842f07a600f4021907f0096484c0248d4c80975314306804b054a0e3cabb8d488097183415288951a920ecc33682b08093484c37b90d50b7e1a5c44a83b2808b140c251803f0d8a13b41e98655057a1ad41c58876807f195401f804507020e2c15e4047873220ca022c655007e21dc35a8494808707fca78403f8946140c8e58d47236100f632a8599290500ee8e58ef0805719dc30d867880230cd4199838e801708ec01a828306524a6c86f400980863c0400592b71eda00ec0088fd91bea37dc2888fc10012136440484551fbe46243e5874b1fb23c047b681d5158247ec0f8806721423ea2005c0431e0200447ec8df51bee3ecc0ec802b0a223f040048455007e3f7c49c800b00ce1f1c7d481ed1ed900ae04180871dce050c0fb89e480231ba47f140099bea010c96980091f5202244a48057028a551c3738fd91e023db40ea81f913c900260218f011f823f649698f6d096a00fc22a80090f961d2c73386e71f65002601f8400800b051c035872c800701ac05a8730800300247f880031f9200042278fe08003000478480031f9200fc01e88190e9234ec7aa8815214600147d6823d002200247f885a71fc211ec09b922f0926025404c8f411ff201944c28f8d1f763554015403d8012180c7f8400580063f240008f09007e00247f885a70bc100060048ff1000a3eb42ea80031f92169c2ff806d102a204c7aa90a3246a3f547f09105000220fc4024005802200247f880031f92383403d80050b9a174c7ea846b1fc23fb401e80451fea159c7d28ed90b8e3ff4849878c808b00247f88fe100063f243018815214648bc7a092031bc63e92002c00500063f240048ff10b4e498a002c0031f9200247f885a7008a3d040258fa524063fd42ff88132222205485180491eee4b4c7fe800500220fbc1ff84b31b2a3fb430a846b1ff23f547f09087008d00460048ff10c06000c7e480111e1200fc0048e851fe100ae0e98f768023016c0088fad00f6475c7bb802b1faa00247f880031f9219ec40a90a31ba63ff4370900080b73fb40048ff100563f542e980031f9213cc09990fd1eed00ae0088fad00b6139403d91cb21ba017c7d280510db61cec77681110056244412a405f80b600447d6807b23ae3ddc86e91cb09ca017c7a0804d1dda3eec94e92b280bf000c6af8fc880b73fb401e80111f5a01ec11e80031f9200247f885a71c1a383c8e590dd06360f4c05680ab0366461c48881111f1a13c47aa806b095620b401a8f77041e3a2201ec0091fe2000c7e4804d009e01447a08f771f4a12d431b4039809e04cc01a814f09e100460088fd51fc200247f880031f92169c4c7401180223e940048ff10baa000c7e480391e82392c7f0403980123fc40018fc92a9e04e47f08e471ea900460048ff100c6205400192611f9100260048fad04e600f47f686ef00223c2401e8fed253e3e3402d8f77028e000c7e4804900723eec0e487c70199016e0088f09007a3fb494f8f8d08ea00e40048fad256e3eec19f8321184900f60088f0900863f5497f823b007200247d680031f9213dc01e8f7725a63ff427985b1096644f403c814b12761f3c06e90a300bd00f601e803900063f2402d8fbb1ffa16c484b405b80223c240218fd5007200247d680031f920fac02d405f880a3d0202dc4c91ff9010e48992ff0b7a08ec2f3846d0c2650d444a403980063f242cb8fed089a3f82008c03900123eb403380031f9200fc02180110f1e1d243ea8e67012e3fb40e68f8d09ca01a2008c0091f5a019c0018fc9007e00443e187cb0e96399c04b8fed039a3e3427282ae802300247d680031f9200fc0088f8d0ae6100a008c0031f9200447ea805f1f4a13947f68dd71ffa4b4c8ae8f768023017c7d2823b00123eb403380031f9200fc3fc8ddf233e3e34153831b00e61f5c3a58011012e02547bb81c50246016c0a580910ce6518a048c12b1ea901ce004827080bf010c02f874500c7428c0314069a27a3f52031c0031bc63f2202fc0091f5a000c7e48043007e399c4188fed1f1a13947ea80091f5a4a0c18c40438006010c7e44011887e1e02004c06900123c240018fc900223ddc0248e0d1fc2114403980631f7632dc7d280910102421c92589491ff2017c02b8d29028a3f544f2846903f102467f0800900e6018c784801100063f242288069028628b44f280858a3a07e2039cfe1026e3c22031c0091e1246747c6806500063f24228806900223ddc02480930e8a428c6e9806280d3002478480111eee074c0e38fbb233a3e32004ce0d122e3e9403480091eaa3d047f0812900063f2405a85b5051e0922004c0691e82383448b8fa500f6436c2f4940900223ddc7f0828f00063f24024813500123f5423691d5230e04440e281b31f1a051c0398fed0dca3ff425c875a80e7113490f406980063f2470689171f4a16d403d90db0bd250241e9831b00223ddc0268069210e0ad409c859324da48840538fd5086e11d40d38fed1f1a01cc41640699eaa013403d85e9281200447f0808500d23f5423680ad06b64722034cf8d00d6000c7e48e0d122e3e942da85e928120c6c03d80111eee10e44168fed08ea3bb40568e0d122e3e940088f7703e601a40664085809a000c7e48e0d122e) (q (ReplayFast.packedGroup 6 0xfbc1fa83f107e6493c2ac88010fb20cd44c683af1a2a221c23089ad0a16109474c43358a6a0fd41f7854b0ab21ff43f284bb0d16201c3df83f3249e0db4aae8f5308de055c0e2857d0af2100c6c383450d6220f441384050be60cd2202c5790af60b2431f433588e60cd4442406780ce10144d840678a8e14d4210854b07de0fd41f883f3249e15641b487fd100241543ec87030d16101448d9471135a118444380e300ce1632202c53507ea0fcc2a5924f06d215643fe90550e06201c3df836d2aba15f42bc8571080a361c8d4869488e70ef444088eb10cd11c61f783f50a6612f2237c3ef07ea14cc2948d3688db37444a8446b8c724dfc8ec44698d4e09b221fc8770dfe026c75f80690a021024304433787de0fc4a2b83cf0bca02ec1f681e100b23f0c2728fbe812b140426b406587ee0254032930522da26d2032cdd108d20cdc4488dd113ae1c7403282c2866f10fc29a86bd08d621b41368925066e012c48a446b8d7a354438e950f112d11a623486bd08d6354438e91ed0592260a235c43f08d61c74495446b887e0b0c1ed82c9121d11a60ff8dd1016e265437e843910ee271a227c1af0a1e05e46d0409587ee02546e6899d0a06128c2a48dd113b614d40ff844f136e10fc49793b513560edc1a388651cd61a2c310947109a6435c04d91b4889f113c0f5892e889f374421f89da88430fd41f981fd0a9a493a04ac9d308421a4c4ce8095136e113c39389dc889f37444ed8535089e277204ad2af075e37444ed843f125e49a44648467012a345444d4467895606dc0b89222812b37444ed843f125e0fbc1f880950f761f6423089c3084a025c24b40958592361c4c389ab012a216a227cdd113b60fd41f9935906be1b4444d90e7130e24bc0fe854d0c0a00ca210c9d31ba2276c29a83ef07ea12ec3f388531ba2276c29a88d30ede25b220fc64b1a390fde6e888f70a6a0fda1c5c877047608141018de902160e2a1fbcdd111ee113c2a583f507e6108423383f7083e23321fbc21b07ed119e21088e91ba223dc227854b07de0fd41f883f3249e15641b681fd10023d4c46687d90c7236ac44f8461283e23b2210cdd111ee113c2a58421119a0fd41f98d65249e100c1a28467113e10141a588df06322392233c1af20c2370419288e4889f23fc8b688fa887f153421f444b8a3a21aa083c2290203041c0808034887f07f41f983f50a6a493a21cc539066d10ce1ee93e7118510861fa83f3083f07f492744199d3235f473e44038732100a200c401219510161c9834d08070fd41f982a906da493a200c4a7012d019e083806683d70eac1e781ea87ff1c9c4b043f790d223a4a8688cc87d7411c249953080cf040403385f287674334251820504060ecc0d8843126550ece0368035082613521c5c41300690e2694e88b2870f1b1413643559b4a4f1a19cc7bf119d0cde1f783f51bb21a4c88c4335875e4d12199c16b02dd0cbe1a5851a86570fbc1fa853b02be2704a2243218c4219ba18cc2db28090c1e16d83551c650c0675f86211ae243ca160c42509de125424b84a9095619aca8180cd081e025a159c2b30e090ade29e83ef07ea057c4e08d8e856b07f41fa83f30a461de411042b38c423afa158c6bd22e506ee0dd88f2855f0eec2be857910ba1dd43dc8d97044246ec9e342a58a32166a147c1fd07ea0fcc2a784971bd603c43ba91d8850b0e9c89d427584fa0dcc170829d20f6015c01a42738e222c8a138d05110b222c2136c54703fe140c251917301364332132c3f307ea1e72104d44b0411098e308847e849713ec6ec824b10aa14843da802884c33ed41928f8884ab152c2a68bf48493152404b824907020de41f68023209109260ff89350a5d09166c784fb1299090605f8d1a847f08fc1208a9502ce2c2a120c15d02c22e2211fcb6b15d6057c66441398a4a123a01cc139284900860108038847b008435f423b8042220a118c0211aa9027e010809e844b00842f6420f8042358a0f6c021086507ae010859e83d300844de41e7804225ba0f1c02112ed008e010802283c3008469341df8042229a0e9c0211129073e0108d18839b008468b41c78042343a0e1c021186d06d60108c16832300840da416f80422ffa0a5c0210e65050e0108bf88267008459e412d80421a1a094c0211575049601088b6822700844a340e18042196206ec0211281033601088d6819700843fb40b380421f32056c02111f10266010872e812f008433940958042044a049c0210c51024601084be8113008420c407380420e1a036c02102dd01a6010833880cf008419540638042037202fc021054900d6010803480b708441b883ec80430084031805b00bd018e48180630042250a031c95500b624cc03188d105960b1443789370462255c3e2806586e23452031c05b126625541cc83df047a0b1449b823112ae22b43e2834506e20f4c1208e3c80b70a1c0704021847e08ec010805b07521dbc14e80c111a218846ae405f9266250cab382c510de070c49b405b847e08ec8e2802080970ebc68a404981c61524087858c8087038c9eb403f8a0e458a01ec5350aaa376201dc655008a00f401d8111007d00ee2518503057e010c8e5803b2655010e15f85030d8a0f4c8c282c10eba13741ba83890716010a022c4a30a0610bc6a34043850a53143248c170c1a) (ReplayFast.packedGroup 6 0xf1c1c0440588da152c00b853707ea0fcc9d487fd0ab607ec3cf885507e21dc43dc885d072e0ef42d083e10abe3c1c3538345026a4ab444082f70b15100e201846d0a96005c29b83f507e64ea43fe855b07e21dc42028f07026a21c2202c46d0a96005c29b83f507e64ea43fe855b10ba268444383c3093e0e044d6440388da152c00b83f507e64ea442e810f1ac20ed41fbd30b0e1d0fc600b846d0a6e07ec1fa83f30a96148a1f7c76d0fce11c21d9c6c10d6e017a195c46d002e13ec1954387821e126a1bcc6c506a50db61ac907e865b1414179c545076507ae2a481ff291e25a42978105021612ac01a41bb83fe523c29789690956025a00bc01708d9019670094f8802f14d400b88fb002e01941f781eb11da026c27c88f303760e2c43441bb802e01940f588ed22da23fc27c88f3007623642a584a303760bcc13281fd119a36ac16488e885e70f1c2a581bb002e019427b885d0eea1c3401986a722e223320f5c0170376019427b83f1084a45b46ac88ff11ca152c1e1838103d621744668265035e0b0475542318946523ca44823121e5050e30886f9028643b20ddc01700ca13dc44f84fd09f623b447984a303760ac447f41bb802e227c2a5806509f623cc25184fd11da13dc17988cd276a23941e1842522e64cac35381970e1a217c3d2832d11be1a840dd42f3802e019427d88f309fa4e3447642b5886202ea0f5c54b03fa0f2415a8265032e21749f284f2830b26c427d88ba8177035c0748034812b1524a478969283e01fc01a820f017635fa00bc065012a005c0c281eb051f0a3c27d930513a507ae0c285350afa15e40f588c911760e6435e82f31146153400086ad0eca003a179c6bd086507ae27d89d313621af40f5892506da35420f5c53507ea0fcc0fe854d07761ebc15a87b703a24ef20c2c535030a0a3c0f59305125e07f42a682650eea43bc1c389aa851f4c14464418589ee0a3c0c282f31191061627b84fd030a0bce35e84a307d613b20c2c18513850a3e6e6853507ea0fcc136892f119226dc4ce81fd0a9a0eec3d782f284db1af413642158a9a14d41dd914683431ce441b8694802f019404a8959042a0a3c00b81a086db1c744e641a1873214d427b83f507e6394c49281fd0a9a1e743d787b9109a273435e93bd0e061c741a294b8802f085414784f90a6a15f42bc83f11ca61af400086ad108a474c00b854d0aa6247c2128fcc802f0e640e283f507e6003c93489151bb221340d087ae801f005c00783f507e607f41dd87af056a1edc0d1832507c10a3e1478e5306da1534982891a86db394c29a83f507e64c144d8891b0ede49a40fe8963131a1ebc1d18693109a1c0a147c4f7136e274c2a48213213613e491280d7138605ac04f836326f200d210ac215224e0de44b540dd87560f3c3f9824920b1025606e81ff012a08541bc8876812b037403284f7012a13e41478dab035e4e7c9d183b5089e0db42128535132226b44d183918d2622921b6c54b07ea0fc41f984f30d4e1c3442e8ded1bd50da605d81f126da013401a428f89f249a42a58535051e0fd41f98991123e37640fe933e851f152c29a8369109a376448a8425051d0da61fa83f107e60db219bc17901de4d9c0f381b1013a07c20d0c1fd1209025606e854b0a6a0fd41f981a1066e26c46d5809512490cde0e2854b0a6a005c00783f507e60ef41cc8337124a07f415a82af0f5e1e7442287b710ba474c1f0870d064a068a19bc3bd0a964e8c22789a513260d1c1f087bd0f6a156ca8b849f1119068606e81c500ca13fc3f487ef0ebe20e440c89bb038a152c29a83ef002e003c2bc857107e20cdc4d88399055e24940d081af1f063e1423285fb1f150abe1fa83f303fa1e7415743379b560da206ec06509ee037427e84fb066e26ec1c88369924a0f241b4439189f64e8c4d283c309fa26ec1b4c54b0a6a0fd41f983690f3a21741c0cdbd0e1d0da61f8836886db1ebc1b4c4251bd90cde2a5853507ea0fcc19b81fd07921e7442e8368866f152c29a83f507e60cdc1b3836d07861ebc42687030d160e04a38891e87034e8c0c289a2866f0cdc0f58dcd0946152c48a891f084a09b4362891906920b4442343378a960cdc3db885906d311a438643379b9a0cdc0c2899111d626b20c2cdcd0946151c0ff818520ae412426a869d06f2130a0c2c4a302e606141b48e7500e600d4216932a86d3128c2a381ff20b20e042974337922a23ac48d43358816033206ec0dd10ce1dbc68a935911520e441d788bb11660cd44519303058a22ba19ac3bd0a9614d41fa83f303fa1ebc3db884d277a03f438282ef0516482a06ec0dd0a9614d41fa83f3066a156c3fd8df30f5d0cd624f88bd291e25a4124c115049103762a5853507ea0fcc451809583fa1e74033c85d0eea373a032c3f700ca11b429a8067012a037421088a281bb025429a93a311720cd445d83cf03d6509c45f843901ba22ca19ac3c30a960fd41f883f3249e55742018df91bda0c942728dc0812b152c29a83f507e6493c2878df880cf14d42a583f507e61084033924f06da557435393590a6a0da42ac87fd20aa1c0c34588010fb20fbc1f88335066e21b4230891f012a249421c891506be142c20c40958a8e128c04a433582ae11bc1f783f11bce37e46f684cb08c6223423089ba80cf019c21c85350a96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d4316805e8af315e401a45c180522a022dfc3bd11d516f636e84f28b730b2460a45b5805a50622d8c3c70dc516a614d83832ab626e22d3cdd9162916969ef80968b47182c307805e8b3f10bc36084f28b2f13f427d8d028b2718c409984f10952024435286070de116360b0824a8b0313e428f457f8b061a922bec4a3036a0ecc2bdc411207d15e619480be8ae71bd437c85b90c2515c629587ed013515b625494e909e115ae25486888acf0ef4a9b4555836624422a9cdd90a8f213442a90510f6a085226fc393105d039e0d884de81ab0354073454389de4e2c276453b893e3f8a29cc09103a6183480f45299a1613e468245238a9a478c2ad952b0ff61ff440380f520aa1efc42c8d9720a215742c594f9277a19f42d58d89002914861b28fbc8a330d3427d82a88a23128c2a2888e8a0b10c427944df835200d226ec1a902d607ca26ac50d006a027c9bc44d18a1e3682267c3490d21132e2a68741006513262f182be81cf039c01a401983461d8c00c4017894e005a263c357253913162a68535079245f469e8135024e3f72260c399296a4f1a25fc53d07e9001e2d5800686731ff440394b5067112f61ce820c86631bd419886fa89770ec4a854007800e46da25cc0bb213512d606a852502de052c0aa44b386c64502147c213049315241248229051e1632243c30d23464e6a0a7c14f21a111ee2d584758d2a20d423244738dfe4362238c6b10fe21192234c627000f207c2344005800e0012001c007000511be0038d34846b001c11a446d800e365200cc00700310056003801488d3001c3d84465800e1f6a231c0070e6d118624d84a70131113e29e8e188873026c267443387723822190c7fb0ffa216482a870f0e0a18e419044218ed641546c98d3d25e246ba20cc34b22bd10163fd9051025e4762201c00707460f2429a855b21d21fec3fe885920aa365c46987050cfa175c2d5862310150fd66508127026a54aa1f9d0890ff90f461e8872126bd0fc616d8d9287df18cc876438990b24f92195c721264909d60488274856f18343188678851f035c0a541ad8ed606b2132c0ed21e508be17894da835b001c1d2853d286e08340a38041254906861e481fd20a2216419387ac830b14f43b4884d02e73d2c8d7401782e65222009c35f2931003e3ba885d1b2e51ec353819706a5001e0078959000e06b4a84871d139a001ca84871d00260cac0d088c28027005c00386bd22060e940d683dd002606bc117850f2855004e009846d002e22ec0c2944302be0fba0d6c0070dfa4a620d0ce53000f001c007892f22da24aa009d305002505a60d081688027003c00980071b5624ba009c00f08da005c00984f7035a4c1446484fd1386128ca388db72911004e9828013002e003c46482b713a5004e00b8007001e4c14497820110ee0c0404d4007851e11b42a680170a6e07ec1fa83f300260e94291879f04ca1dc442a87fd20ca1c140ca8007260a26c21b3c5bb041d004e00b83a5002e07ec1f983f508da14dc2a6879f10aa4ccc00b846d0a6e15341f983f503f6148c3b8820d0182435a003c01703f60fcc1fa846d0a6e15343cf885520ca09943fe85230ee2083410587bf0ef215fc2be80070af215c42bd83bb042a004c1f0428f88da153400780170a6e07ec1fa83f3074a148c3cf82650ee221543fe820d20ca1c1406081950c42435c4e941ad801e0a3c236400f88da152c00b853707ea0fcc0fd879f10aa4d3c1b3800f035a0d8c00b846d0a6e0fd41f981fb0a96493c27b879f10aa0fc43b893a90ffa100c3939383005e0e244dd4403802e07ec1f983f508da14dc2a5879f10aa0fc43b893a90ffa27341c4c3a5048d0d9e236854b002e14dc1fa83f303f61e7c42a83f10ee20d9c10680c108050d9e1d28016835b005c0d683a5080906b61fa83f308da005c9d4885d0a960d9c0d6853703f6493c45f84f9070222f21b3c1ad001e0fc43b8801706ce0f241e383c3114622bc45c8359080a22fca5681bf0d8a0e22202c01708da14dc1f88771041a03042a583f507e607ec3cf88550807519438241ad88da005c29b83f507e607ec2a5924f09fa13ec1f887711c32003c27b81ad07920f0c2018405124a264c4d281bf06f1101600b846d0a6e0fc43b88367041a030487944039376247c49e89a2835b11b400b853707ea0fcc0fd854b249e13f40d689bf035a0fd41f9846d002e152c29b81fb249e13ec1f887711c3226644e682af8d4251c20d6c3f507e611b400b93a910ba152c38686a70a6e07ec3cf8855269e11b400b853707ea0fcc0fd854b249e13f41f887711c32003c27b87270dea1bc41af86111321003e236854b002e14dc1fa83f3275207ec92784f710ba06b400782af1176061427e89ad09464ed44d083c307010abe236854b002e14dc1fa83f327521ff42ad81fb0f3e21541f887710f7215fc2be80070af215c42bd8397077a0f842af8f07026a4194382819500270bdc7a58012801f06b41f8877107ea0fcc236801727521ee429b81fb0a96493c2018397077a0f842af81d7001e228a0d6c1c5035a100c482800f88da0fd41f98017275221742d085370a960e5c0078765055d100e236801707ea0fcc9d4877510ba373c48d41ad8806544420183d5035a11b42a580170a6e0fd41f993a90ffa156c42e8405110e127c4d6928d12ea) (ReplayFast.packedGroup 6 0x3fbc7eb806f0fa642cc27f81c522f214848b38f7880df107489e841b00de3ebc2ec8f5724aa3fea290c7d3216613fc0eb852083b3128c28191730d8a36b42128437008a12bca9d81b7037a3fbc1168fd721763ebc89e87d3216613fc29081d703b23de4a538f0a8ae7026c241ce1110ed103e03085030946154420782b10e55103e2a88061081e140c3b7809b05e6026c28184a30aa21cac35e88770a8a0e141bf87c1298a1c6c34e820e881f535439542a3835206c4073832905450fae50194ad14ad0796505908b14c10186030876f14be2a048458a08824f281453b908b14b10186030850f03ca0fac03081c50ede167c09394f509e613bc2e384ab1fde3e3c7eb840f03263de40f986d30dba3ffc7f984b7088e174c39a440f81d6103c98041f181d6123a093c1e50b3e0fac03081c50ede1094218809b024e3fbc0f88e2f0af21adc2e38ff7053e120c7f18fcb093e16b43f58ccb21162e2a14fc29f091907c60c9839125f207c214fd2c5053d150e04b8390824f167c075843b0d6e13a47a181271ead13a62e380eb09261234486841500bd10ee07585c909e212a42e3848e83cb0fac03081e501ce03647a181351fc5079603083eb0b4a079420680a308f107963b78061035e0fac0758f430b4a3f5c7f781b303ca1a9c35e84e90b663f2c21d86b30a96150c5ec870d16522f34a6e8be083cb01841f580eb1e861694a7a81311e1607942b9857f066116960d881a909d6109421785a501ce0e4408b8fe3093e32ac1648cf28b4b03ac7a185a50ae707942b945b380a6169689b8fe287d701842a883eb0aed1246212849120be12222bcc20327bd1246075840f092115de1fd84f30b3e0fec27884a90b8e14b42e48e2f084a10c404d8577072202642d2812a8aef0fec2cf80eb081e172427884910952171a207c05300ba07c21f5c55100c206bc2078425291e53d41f580e701b21cac158856f8a4a138624a8d7f041d108e1b8829a87d70fac00d440f8aa201840d781b1081e02ac1f580eb003643e2207c1af081e039c06c9546881f0fac075801b1dc10fee35e872a87d74df439542e1868e388a030c2e10a16018203acab109f62fca030c76f0aa20fec170842500c2063c36294f500ea000418d843724723fbc7eb85dd08361f3c3e990a30fe20fac2d943fb85c210942a8876f00c253d421b818f0e563fbc7bc8fd7283e523c31c92551f5e44f43e790a322ba3f2c20586a51ffe12dc6688cf91a160aec5c843eb8ade19f470a8fff2a023f2a170c0610ede063c2a882e100c21dbc0c785510e560cfe7bc853b047d0b861b580758e563de2030c76f00ea018421284370d9a00043d1865706361c240c7850b29ea15dc2d188430faa0b847b891131ed50b866208d4312be059c5444139831e103a095d149091d01863b780750d9a00041eb93a30f4643c4872831b0e12063c2bb853510861f541f584f70dd21b84376806106d602042ff819707f61ae419e8f6b08460b842188493072102064fc8a132116286a030c07521e21dbc1f586ed0dc21ba436680010e120c6c2bb88430faa21148e987a30cba0f5c9d190e509c21ae419f833d05c2171c21180610926020427a9149027101860c7839100c210c403d812b1ed60fec7af412b847e39143cc8f4d02563bba270d0f10dda1b8437484f70d9a0004384831b0aee20ec86285350f4619749d1819709ca13840e081b90af2171c211910b006a0e4406c80f12722123496285af093e39147ef8b011e0115e617194e88847197410785c7082a09442e543eb831e0fac207c9ef06d63dba1f5c6cd0f4619741f584f109e6172425484ab0862124c10785c70722105424443eb8f461b349d190e5038206e41f58493229253d4276820f0a4a35fa1f5c39101d602bc77043918af2036401a407580ea109435e850b26fa193c8b994f502a6523ca319103012e195c107840f0647168c23b40758e121dbc0c786bd26fa0004191853513de0dac7b78f790dd21b843768f711eea3d9c2e8867d0d5a211442187910faa01d47af83fb23723dac8538f6480eb3dbc0cb84e50bfe3dac1c88423102201d47b2436b94fa281c4f8815d14b50c8e3b7818f06d60fac1918609092e4f6c3024609a6fa429c302cfe31eda3ea47c386e90dc21bb47ed8fdf1bfe3eca191c3eb0ede063c1b5832326fa518c85e43eb8ede0dac7ec836b031e181411f8f6c86471af4000937d208e5424408811522060fac8bb80730c121b84376832286d7127c6658d01225633cc1b58b0c86473ea47b68fdf1f660bdc1918cbc8c1303ac32e86bd29ea13b410785c7082a4c02302c55109fa4eba301c2810541180637e827d118d0d9e212941f272a0d9c23e45ffaa960eec1e28a4a87230e4450b41bb8a9206ea2fec54d0ee517ee1648bc68bf30ef46c093d50ffa41542f245f5877a1fec97688068bdf36043fe9055077a3d4c6b285d727da53e433e86150d6254bc41e924727a917b64f785e19b02201c3df83bd0732178218cc3570631179e37a92170e550e4650d8a150722284a2f2ca1b1bb2284a2f1c9f709f62a0a2f0c3e1145227922edc8630f7e217482a83bd0732162c1f0868b068a28a437d861113e917565378dd914ad173eaae8d650786298a2e4c52509e1092e30f805e82c327dc5418a6102c227dc541824b14c10d0e16d83428b8f)) (q (ReplayFast.packedGroup 6 0x4e4caa580f1032e1724279859f0af210c421d8390825b0b6c096453b8d82074a29cc6f50df21a7c30381d28a4750d429c864d28a1148635386bd0d8a1482096d30f025914864f785e30bb61682094d20d0251120e057800c88730eb412680eb02fa16a2207c6a30af5021e25184ed010e46121face13090502a605480090d420fd42819435094640fc208804503a50fd61fa80a90413140c00486a109460eb42a8851128e2479c3fa8209013605d41fd872b29aa13b40438011865200d485c820500221d621fac0a900120cfe10082c18a061a84251947123ce10e481f420980121a84a388572815308240049435067e0b04054853707ea2eaa18bc4f917d9082605480090a42103ca1a8397075a1af438e82c30e26107c1bd837d076a191402f824f0d3e4a84987831701820d140ab82088a430b04054853707ea17ea275c65d041e13162e3917a85830b0485b82c11a96103e00480a90a6e18cc09c84c50ed60b24aa887fd093e103a262c537075a3c1c2af80c102ae123496285a91d3a43ec18b85b320bd103e2ad854b18290b0611681f18592304a0e6c4ef001102a60e680090ede14d405482c9286a1fec82882c1081e07c4202d41f24ea044a160d43522da0b0419fce8b0caa074c303925a858321648288b211b9e13aa0f8c09b0ff641442a8840f26fa1cac708906f17321fec8288b2f18561014a008522815300243b78319045a02a426282c08153002418c94350ff621643b7822d09de0cfc6d3854b0e1e168431c86a7058218cc24d8495023610bc27481f10a72074c05485bb001a19ba277d4350d7a411c88181150cba083c2e3869f22ee3cfc03944eb966200cc5b344c59a961fec42c90b71b4e0cfc2a58380881f2cbc0198b64867f0b245b341cd839a1dbc19f840f0272523c5978b9901e215341dd93150701103e09c937d05810cfe0e6876f0272523c08f82c185922d920e6c53500121dbc19f82c1093e103c5c48b290a9a15640148a9509ee2e24319854705924fb45af868b096e525c74581cd1e7e105c73842c18ab6147c2a682c0867f1dbc262833f0a96156c24f840f245a0b245af44c58ede352c207433f971a0cfc5c9440f97162e4419fc49f0b010b0659584f9165109ce29b85331701094628191850a061b042be423f8826049e075848c810333ec66394ad170d0186a5a87fc801301840048081094615143198139091e122404d8e1123690206004806122da1dbc12881391fc608fc0f282c1024e143c0408a651fdd08fe24f86b3047e15fa128c00900c245b43b7813904a2049c0f282c1098a18e4139854b0a6a0ef43878f5309f2281ca6e8a5a84a3018400481390ede14d485b916d067e143c262863904a2159c2bf849f21d240e41e384f9193d09463b78535081e152c1de90e90e1e3d4c24f885d10b215b482a8251096e4fb2262c63309362434337811b0c1a0ecc0f8433f831e0cfa207c53b0d6504e628581388583063c1b58f78801301843b780090946140c02285450c6604e4a2a809b0826104417985790316074c34b91e680df1ff440387bf09810026030916d0ede01bc28782c10272002409381e5010209ce52b8a6f2116280a040c0810a6a0f2413984f90bf24f747a942738792281c52d94dd1b9e1dd482887b70981002628781390a6a45b400493870afe127c7ec855b09f21fec5f1841d19f50026287916d081e002424f823f847e09cc84584c5179909ce5b58553165108fe5c484c517d500262a5850f0a6a478c2ad86390ff61ff4403849520a221643b590550f7e3c8c6e7823f001209cc7d98f9f102e157a207c5350d66127c7ec84f917ea13aca26952a858301bc28780610ede14d48b681af058213bc21881f10d4e1b14207812703ca152c2e784f914de281c52d83bd29ba1c92207c06100de143c0d784ef086207c436286a7058242dc3b785350a42152c207857f093e156c2d88d5683e318cc0d7850f1c5e17240f885428aff33bc5bf908b197d103e3b7806100de1484287840f0afe127c791457f8a1e06bc16090b72aa115b624f82c9194d14868b685210acf33ec663908b170d14868b690b70b7113be319849709de046c08a84ab066a00d2275c2c9196507960f28a82881f143c0d7859f0daa18348b884a903a508fe1a2856680df01843b7853522da01bc27b850b0dd21b84376823f081e148427581608a43152c2ac87fb20a221646e7852117962f8c2c68aa88a430ef47a9863924b513ae0c786b3093e3db47ef8fb31f0e072417b8af2881f13dc29a819709ca125c24a80f100fe19549c891492836551c040423f80de1b5c3b7818f00c218cc11f84970236045419a8073288e00d219ac0eb130108fe36b84e5085e10c41f6822906f604542b6937709d200d2037c06100de04e6212861129ea11dc19a941e825310941608073022a125a037c76f00c214d48b68139025201bc3e4840f0d6608fc0ec8251083b414442c8dce881f127c27c84fd162a148c55642518ed221342af8b6b1bb22e220eccbeb09f62aaa094c18f025204cc35b86c103a607641f6822906f6046c9bb854301d653ba0ecc6b70d82074c0db81bd09d6150c24a8251082a39fa094cdb903b204a414fc1bd0a85076631980eb053d01be0c78f6f1fb2127c11f406180c2128c257876f0a06103c2b98437084a45cc6d686c503b2) (q (ReplayFast.packedGroup 6 0x2a41c040518012014437692190012014429a86ed0a16143c27b87270752015c1f1939d076a4c5c3d98bab1bb6471c1588bab09964e3c605405780120f3c02886ed21050146004805100ae01fc1e6801304fa0ea490c83590db20d8c8b9852d02a101fe02b811f01b1015e028843700120ea41ef805700fe006c21294f5015a01dc89980bd014e452414d81c506c64cd417485c70b9a3ce41a887a72222106c7e681351e7502b6028805700fe10940048727260a0ea4a0f847d0daa182c190824c80ff00240288dab00ae0ea4212811b29ea01fc01c9505014e0a6c0298281064501fe1e7842529ea4e5423e840d0daa182c8b9864f0ae2171c29284ab00fe02b4095411796862b141228c4081b3515c0044057a91e0146004876f075203641e6812706c601440f0805704fa1b140d98e2f03ea026402a94fc80af00243b787270136036409383a9079a01440f087b30a6a36ac98291d10ab61ff41b183cd002609f41d48057113a47dc8e585830d8201142f4818c80af045c078827d0926198432d94f500be0a5402b81f526560534a6640578a6a065c073821f00ae1b1c58e405184fa51040558051282107861b183cd1dc2078436281b31c5e07d402a84cc83c315848e58496824f002406c83cd04fa1c9c98283a9015e0f8c9ce83450dd608b404d87b30a6a47448608fd91bea3c047ed838f08be0b3c6128abf043a2e9206cc0090e4e4c1409380f101b236ac0f042478eea41440fcc76b20aa1fec12341e18f6614d45d584cb145617f206cc0af00121c9c3b793052a8e1ecc07580d903c2114a0d8c4fb1a01049e00493050e4e12441b1809b03620bcc24d84970b0a463c03e884f044a049c05541b183ee07e477081b1035201541c84491815e3b9a241c5850ac5114e8e8853517560ac42ad84cb0ff62cd460a824529d63102202c07309e50536101814c87f7518c2c980bd0cf210c42de433f95c213e456f4321a29201fc28242e78b4611f2158cab709962a7a12dc29b04b60a5615085c3053509368c786650b8e180a0a8c24d22e6054404d838e8383099c0e091c6849b14ac173838e8413507c04d418da9f61bda0a8c2e709da13c42188150826314346d6412d885a11f2006c45f08a63c52004c00d07ea0022008cca300662f9a004c18d0a7604c4008876f041200240c6800d045a384c708906f215200449c394351fde14d4202895b0f920d84096855b0ff60cc434f8113121a0ecc02f80010df210bc2f4942f10962f5a054c3a501510636008876f052a280c004818d074a292c29a9435001a45b421c824d14ea183427b854b078e0c842ac4295831a003400881391fc6127c616424d801a0044004824d06c213aa126d57b1fdd0636008818d14e5082627b850f0a1604b428f87fd0ed62e1467c8d8f160d06363b78009002200342778fe3093e2e146518cf919fe33cc1e383a50a9602a41c0400d831a14ec006418da4724df400640a990ba0a54430400d801202a40c6800d0a46014c248418d815204e40c641cd8052427c6c7418d8152120c00440a9815204c60088a7281531544004872b002204c405481cd025a06320e6c50f056106362a88009026202a4287872b1ca603bc29a80110aee065c0d8824d01e2087c5f3413180120cfc10440a98aa2002439580a90a160ac2054c011015204b624f8cf281531544004872b039a00443e483fb0ede147c3fe876b01521bb43708001286a37d47d9812d125a3e1c29083251006006ca0d8af5031a15d2096c3ad09ca125ca31940f247902a60578f032aa204c40478d3d152500460968011001250d40548e8b011218cc48686710c0e017a054c011001250d42a3812d1c26384443b801121520024a1a906f04fa02a41d6829d0542093c06c81130a85151e31a85c7022651422a1d41f0a8e09f42a180ef006a02649c045478a6a17b45424543875a41ca096c011025a14ee0048e8b286a10e229cc579013104b6096923886370b6c36283d306ae15549568313293643da096d37d00230024008812d063650d415b843886370034287850b015d04b600884f7015214d4004850f025a13bc542853906360c642f745398a6a1782277d4350d7a1c4c38b837d0d76083c2e3824f209504b62a880090e56004437683fb286a04b4277855100121cac00886ed0dc2142c287850309ee1dbc05485350a7203c4401941b28c6006c9c9818d13c628a44b24539a86a148624b849b085e083c2e3940c89df154400484ef0e5510e60e980cd28a10046054800900220d84519843909d71344a1a853b0a71134634f860d0df510e60048011015228cc21c84918c6614441b081390a464b1482f8d40887706bc9d081cf09a1004600880090152124409c809b09d60034708843b1fdd13ae09c80ae8923004400480a90aa21cac7088fef1c2610ee43b85210bc627bc2a583bd283e193c31c8381032e413c2ed83192abd09361b083ad07220934075817d13720a6a008c009002214441b0916d0d7a50d42a8843b0b9213cc2cf85770b8e124437a443b8012004472980ef286a06c41d6843b229202f427594510b8d10ee1c8849b01d613aa008c0090d7a1bf41d6843b09460cfc35094d5010e479c3fa8175002110ee004843b05631af4a1a84ef291e193c158842500fe45242b7443b815227bc35e86fd0a6a0024277952f0776) (ReplayFast.packedGroup 6 0x14d427e8f528b9f1ff42e2c4fd0ab1149e16085c30402043c24b948f0936026c43b82c50b8a039414b85270b0a123443e813e852f03943198ef9052d171662e8c631596152c0e6432f8ed641542e242c18b86545c2e1804b0b9e0cbc546804b0582352c5b242c180960c645ad83b704022d9c1608b610a6613ec7a982dd8c720e1a0bac62104bd054e16e817502a6479a2e8c64d06420334034841128a90cbe2e78c130b9e170c10081e1021e126ca4793a30c72369c29b809b10ee0cfc7a98ae719360cbc65945cf8b86543c2e744c5898a017a2e7c5c30b9e039408781408b9f170ca8b85c30096170c2e785d10ba70b145aa45d1821e0ee424d8639058a2d5c54585351ea613f409c8b4e8b9f0b141dc8ab5021e126c31c83990b96301a2e6c09b0475172e29b854b1ea64d8401b81d723bd17167a585008b87002451245bda83e0cfa2dcc6a128dd089604b85a90936125c31782248b6f002419e45b5992a0abc64945b38592279a2d8c54505c516b627e8de08b53152404b848f056a125a2d2c4fd027233222ccc0e50c6625f414b459385161e520d3d5130642171a0a5c1a729ad04f69a3814b027916061e98ef28adf15242b7457f8a9207aa226c57f001b11340068454889b113422c845b1e31111e7939029088e3c722bfc9071e4915f6087948e89eb039c27a457b814a0512002c0050e9915de8ff81ee8aeb21743ba88b08ae70b146084571983e0b44614456786b6159a2b7c1eb1cc915b614487ac8a4f043c293456b821e123c293c49b026a125a0b2c4130915051e0a38165000500660ad801889b7044433141eb81c607fc0f589c480c7018c05084da85bf029495f41ab87060b7c29341a58c320f820a5c10b0069018e6b08dd506fa06940d5814b00c64d1a2b3c1b32825136e6ea810f034a06ac09dc06302750e261c484da8047008c0fb4563813a00d2042c0a5010915860cb941684ff09fc9a34547846e08e43d64543874a0e8c545434f8f520d3a0e9c1d3160d14ee39394d28a470e946b3427184e21da2290c34715211156810903708aa3c9a237c14708dd140629a94f888f7185423d44758d521aac23a44659b020fc612f87fd0ed63d2a19ec14d1e890cee13a88ea86171e4c232425386ae0fc20f4c6f9067a0cec303927c838306141cc90c303420a2c8d7409381260e340f440df8cfa0ac406f41b98d8a0f4c0ff83af06ae07b416d9435098e0704897805f03720494a358253006a0c44141830a83930eec20c418d872e14dc2a683bb031a156415481c92a9513be3b5806689db0e541c98a3689b72164828947b09b6065c99444e587a644ea058c02d016107a61ab81e8831b0e5c272818d278e1da40e88d9089d70e6420c44e58abe0e5c0c681d7278d130e088934889330444248c65526dd120e63e81110caa4d2210fc19b0782087a01ec4f9007911b65fa8bd5099e2f7a20dc50b0835118e0cb932288a721841c0442b84b61da220dc6c50835107e26880cc88370d6443543fb8b1a2f4a1f7c42510950f7627e8cac87a32a8c27e8bc2876b2acc27e8bee872310bc425433f867e13f427d8ca6871f165c58784f9162906c62a893af09fa06c21a8cb1b09f6342a199c2c7190907260e488ee8253109409440ed876203b211ac66b090508c62808230839705dc199418d8a6e072a038c071046905360a6818c82c30b240b0414d8246053209ad18f02690c2e18585b486471c9c1f7428587960a12190c6ff12e10c5638e841e80ef0e9c1e8403980ee00e20f6c3d303d90bce2e284c285c70e946cc42b18b5611b211ac5df04690a061d2831483d30eb40f4427587720ef41dd8bc884df0edc676425b90b20e02015c535005508ce29b8397055108a61a683930551087e0ae932283eb0b3c19e41e187ba043c328849927cd074e1628ad683070d14210410796b6137c5ac410188ce041c06d80cf020201cc114410788ce060c0838073020205520c1c3af030608420c6cca302c30b1c63a4155a0b20df405f4151a86a1a7c02f414d9b1a0b2c62941358b0a0892098c39f22d504a6285861102524f12015c39905510026004802b02a24cb2058c27d016100ae0a8802b00120ea42cc83e8823f4e3c535402b8056054409a402b823e002498e800902a253441e7802b0a6a04c47d58161029a05542ac87fb0ffa415413885e482ab054408f802b07de27ba0a8c0090e4e047a0a6c9e9149e16345234135a64a0022099c09b065904c69828008825722841374127a83a3c2a079c42b0c1603ca08fc02b1465045e38090cc81e71b042fb40eda5ee03b412d40d981ce04c205ec0f501e6118a058c267016208cc1c740b185c609a413a40ad8b6e52f2053c38302aa0ca2028c07900fa4caa015c00900a24cb4004802b014e014437780b0814f029c02886330cf1029e015850f0a16140c3b787b3022d01fe54d84fb172100ae0048051016201fc02883ef001201fc02883a90056183430386dd0dce074c2b5837b07d100ae028807f014e011433c802b026606d437840a780120d8c057805107524c641af807f29a60fec78b865e80ff014400480b100120d8c1af805107524c64982807f084a507ca4794f50b0a534c1f4801b28c60df412c859f0b8e0a7203fc05100120d8c3d9807f094601140538df52195029e37f85c70b1101fe78b903880af)))) (q (q (ReplayFast.packedGroup 6 0x51e29b83bb0a9a1fec3fe90510ed6051a195c40d006909060528366828f157411181470abd07a61b0831503d234743228150828f051c78341e98a1e34920bec50f066d008e052835d010a523c286817d020a008a0ebc3a30a9a07f429a855927321ff43b590551b26083438282cf05b60a3452483c10f29060e1d683bb0a9a14d42ac823303061ff20e8c06b08de082a0c3c35d074e0884111819701e207bc2bb809d01420e0c120416d8a9a41446c4855d044605b46cf819d0655031629b853316c100661d082ff018a082c0208018801f003c604407783d64bda007c187048a07440078aa300ee2b9c393835f074e075c9ac8a8d12f20dec6c9806683af153445589e900122b242018139093e2b7a0e8c245030e0ffc1f3854d001e1c9c1af81e9083613f427d85e90bee0f247de81d703a24c8a20dc1e90a6a15342ac8253083507a60ff85491b9a14d40f4833f083715342ac938f0ff6414442c846683d31c9c1af83cb05b6106c362809b06a646340f444679b9e326a1ffc245030e1c6400743e7801e14d49828bc90a96119c9ac92af03fe152c29a872706be0e9c6e68009178a2ebc27d80290ffa415407e868b07ce0f2c16d86c521a64ab4188894b0de50f9e004872706be0e9c5df83c32aba1a9c2ed83e6801f2b9403b8bc70bde0ffc27d84fd0bde17dc27d84fd06be0e9c2de85b505b6003c6c98b648bef2d9c6598301195916f627e819b0b3a413c3ba86390b7a1a842a282e328e22d7a1ffc5350a9a15641ff82538ffa1fec1af83a707960b6c1298ef316cd17be2f784fb1b9a32c22f7c535271e153429a85590ff6414465a83c92aba51ec353819706a63262233cb21039a2f142a284670ab208c41e844678a9607345e282e30ff90ffe29a8466865701040014187956e09140c3832b173a0ffc0c68b3487ff15345ae8535039a327c2a283ff09d70b8c2e7432b9b9a0cac19fc139067d0cae3b78b9d0a9a373429a85590ffa415419584eb0a9214043108bfd01c6123a06fc62301bd13ae29a8ca5193e0f2427d82f8865737345ce854d255e500c3b7832b0bde13ec1dd84eb192917be1dd871d0a9a1af416183151a3a00ac322834502a2176a195cc910a6a4e3c27e84fb07fd061e122818706562e722f4cb5f055e2d821ffcc9d055e327a195cca3031a2d920c3c24507fe0cac0c38bc70bd213ec65845e98a9a14d42ac87fd20aa17a428085ed8c42010a2f4cca50b530f2417c43ff87fe0caa233d38f19310ffe1d78e650dfa15fa195c76f06790be67ac93dd27a90b060ff8318850b03c4142835313be1b248d9849d0b0a187417c42458656545c195824505820ffc643932719190ffe840926914962d741ff8ca50a96119c0048c4a88cf4e5c651849f027232721ffcd4b19450cae160824506560ffca868ca287ff09141ff832b19190ffe1ff832b048a119c5728a5301ba002410085a909f60c6465845a996ca14dc2d485590a9632d22d4c7fd0ed64e6c62a854b039a0c64627446780ee0ffe19582450582328a195cd4b0656543419582450582321c56e804b16ba32942a581cd08d2327a195c24506560ffc56d8c8f0a9603745ac81cd191210ee100843e865709141608c87194a152c52582010012312ca8d813906321f249cc825f16ba188495784670b510916122950f06550916195950d048a0b04662843b2a2e0caa21dc32b2a1a0cac12282c1198e152c5748469009233040e68b68865700241958245144d0cae2f4843b058209142f6832b198917b66a585e9887636ac12282c1198e331412282c118b2152c21d828f16d24e5c24f8139197d17963fe85e18ed641540b9443b848a0b0421d85e1260a33122f0cd4b0875177629a893088770914160843b01ba08042ee45dfa1ba1a6c24a45dd95722cdc611854b039a0c6460e41438a16050a21dc00914ae0b1c62c4245848a543c21d45d998ca21ec66e443b848a01dc21d45cb8ab21fec97287fc887709140048d4b0679091621d85270489170e1578b7e8a4f043c24b84311baa05040db81e2848b091416085270b964abc2e185d88bb71bcc94886c28bb3149c2db45cb94060024aba45c3a86a119c112457d8ede2b62293c35f20990fc62d88cf8848b091429b82c107e20f1c29383ff08d20e1c31c8f530ad704e43e4452787e20f1c29b950d0a4e0e1c31c8f530afa1f22293c3c70a9614dc2a283870ad618e406083a522b511a610085d1070d0fc61f883ff18690fc6a868cfe800f152c29b85590ffa41547a981fb074a097c3818d77000d091612282010632015e02b8a8500120cca02bc0090a96015c64081cd15ad015e2a5853700ae15649cc87fd0ed62a0443d89f480af0f1c2a583f113de015c54043f1878e152c9cd842b03610c6643b809b046308c433442458632080421f800902720fc456c8a4518fa320c24f824487e30b1c51a43198a96080400483190272026c43b83f108d22b340e68c6888d30e941e3854b0a6e07ec78b8f532492156412f863b0c7a1aa43fe90551aee1c0c2d5846887e308042a58139013621dc1d085371e2e0fc42ac42dd893e4e5a160c527058232342e195170a4e0b042e182dd00922d6216ec5c303c20e5c2e1852705822b6c64783bd05ba172a293c5c32a2e149ca8785c28a4f149c16085c307720124087948f09362dcc5478b6b0c72) (ReplayFast.packedGroup 6 0xc5c5f9414380a2071c12282d70e4e4c141af83a712f20dec2318143175a103427b81d909a21a84920440da86a0ff431c85dc87fb19d433b860700d10e2e09c81d885af0b5c982935917ee152c5588b2f039a093c5f943378a96287c5dd9399165d0b5e0048a1f058e2eea16ad57723e90a8e37e8545048f0e2c11d83190af20ff408581e3221d08661d2854d27aa552c2ac909f03a107e61d683990ffa201c4848420833f15340e683a50a6a156419e819f0ff906561d2824682d3183469c84e309a1054ea1a84a30a061514022840f00d2017c066880e8257152402180e32685014609581c702a615340b481f9027201442068535073208641518271083a36743fd8703058a300427c8195169d0a8e0288139081a45b41628c7d09f2320a10cc53522da0f1446a887283f305a409581c702a60f140ff8dcd0a9204e4107809b0af214bc10c81f9059227ba10cc549075e08620fcc5491c86077c218849701e24f620b4c12b038e054c1e281fd054614d48b6813900a2103419b81c508de22840fc8cfb18e22e0466e806704f20e8c3b590550f2a082c1069065235e0b5c16a80410b5605a20fcc54d09f22dfc67a8c6f19b60e940338279034207e2237d16d0a9a15643fd905110b2373c61a4051a86a014219bc54d081a1f242ac87fb0ffa414442c876b1b9e33ec63b8b8710f62c22151c1c7078a07fc1d78dcd0a9214d409c809b0a5e15e4237821986c2143c0bc82a30432139c19b446f8a921f249ea8e4303be03c49ba4467887e0e34196446386fa0dc420fd31f00110ca6072857b052d054e0959435083e014635085030fea054c028843f049e011403491f480a30eb4004931f01ca0ca40288144883f04ac1228139081a3cf20ecc1d909f213f4556441b976e13e45da440d852e002219bc0bb2a66125a18acd810a3e288424f8bee82a350d438e86bd062a3474322815100be1834378432baae21232126c50d0655083e20d80430dfe082431780cc83d714dc2998b2a83a71d843d64141972213e45c5412b848a071c19b94350aa22eac0f581d3075a0024072824f028203bc1b0850f041e0cac3958467049a04ac4508c41185630ec36084f91a610506127853503a603940a080f1272601fc0c68ac483a70ee40e980ef06c2143c28885351b1a0b141958c8118f613e446a84631909074e2e9818d03a507ae12281c703d60cdc0048d8c866f2f9c1e2854d081a2e1429b8337083e088c078948f049e126c6798cf90c7213e40e68931160e143c67f80ef06c2118a20fc3a50a6e1dd4828876b20aa0fc43fd81950e050cde004833718e910365f381eb1b9a33e429983c50a9a07f40048a7318ea0c34831827907461dd427d879520aa2c1c167870306c23872151c0ef075e152495781790432035c05d80e70a09093e35082af0946140c2a284d301360ff41c541eba86a0ebc7328043083607ac2e3852b01361b046dd420fa86a143c1b080ef083e0eb4233865d0cae083c0a885c7049e4af4151840c88cf039413f849b270a125401a842f09d1118e35e86fd286a552c9ea819701e2167c2e484f109364dd469781510a5a083c0f186f7138a524220fc6bd0dfa50d435084a30a06011443b87f5010e103c9e7805e88370ebc2b743ff909a2154828873f04421584a1b42418a1e090219bc54d14e6121c5c2432b884a0294a4784790216041419542898a6e14cc5c841eb8a9207ac02186fd295e08220ebc0e50af5071e0078c08835b01ac00c419f8ed60062007c00f048a067c0d6932703ae0e9c1b08535196a152c5e383c9051235e45b284210eea1ff4a3d91d90ab2065c07884f703e607dc0a08307013a03440e342898012075e99381d684a713e424f855683af2f1c0eb81891961075e62983610a9a0a240eb8cb50792094c27b84f9060e32aa129c3a5040e153429a833d0ab2094c64c43079c7e02940ab846303ed075e1d38cb518a61534054936b0c72075c27c8307283e2932183c4ef1d610a269348b6483d30d842879435083e126a0cfc00f048a0a240d6819f04ea07a418383371142144464a4307848a003c14481ad033e09d40f48009066e0d841ff854d075a108442e87750f72157418393bc87ff35e42888b60866f0cdc4508c0a866f00246bc8b350a9a0eb41b080a905024ef421087750aba0c1e192870d182907a61228b9c833f2f049c3819f03d2228464841e9994a00246bc8b5d02460a1c054936b0c7225cc05a84f9283e32720d6c00f03d2304a0cfc511193d02d61e0854d0a6a1564aa593d50ffa067c3b581ad016a34f2144c00f03120a240078245060e30345fe850f066e22841ff8c4f19662d840e08c9487ff0e642a683ff18aa31245a385f521860a04444858b1b121da40ca43ff928a2cd40e08c0a87cf0eec1cc854d0a6a00c49c9954b04be35947a987fd0bea01ac3129055002a1a342c5433d8a9a14d412f85590ff61ff40d0876b051a34f2144c245001e0c1c5e08baf179209d4a90828903122f12144c245001e152c1cc850f066e22845908bbf03f602a414081850b42233c18f8288860f06241f3833d03d232c41ff850f066e0c1c1dd83990a9a07f46298b6519320614140888920a2157418e82898f5a0a2c1448d5c867b07a419e440d86c21af4a1686f70b92123c244946d1af50ffe0f48ca287cf2f1c0f4c71d03d1)) (q (ReplayFast.packedGroup 6 0x2d12067d0f516f9022e2d58d651ea6175c33e861508e1015e00581dd00020ba400e8535271e015c04590f50372337a045c0570016153429a85590ffa41543b5938f03ba0004174801d0116037c9aa80ce81bf14d42ac87fd0b622e1a045c0010506500c5c381cd19f5015e005854d0a6a15643fe90550ff641449c781fd03ba0ba400e83c91ea65574a3d91d90d4e175c0cb819901e2022c6e692672926070c02b8c65133e33741d180fd01be097a045c6a705d2131c04540cf8a6a31940b98b74811741543b58c6516ea05f469e828d235d015e1e982670685002e174801d0002002c95785490caa126c10485388017002c0ee800105d2007401d816905d2007402b90f50a6a2cc45fa94450ed61ff409c93530629015e87a8be880170774000816900ae2e6c0b4926702e24abc1d781ff0a6a152c2ac88070f7e1ff482a82e9003a234c345808b077a00ac6b28d871ea60d14353863917420f4c16d82d521a60c44a40800a811705a4174801d011606e45eb408b82d2499c0ab854b0ab21ffc3b382e9003a0f0caae81db0116033c05f80e3056204fa067c08b1b9a285c0ef808f17c21844285812c80af077429a854b0ab21ff43b581690616033c02b430b8a6a152c2ac87fd20aa1dac0b483bd1aca14042c58f530bae185433e8b1d1e96001a158c1090385077600082e90da200720edc1db03b905f62eb905520ca19f482a83a5235e41946bb87ad0b561854185402d8caa507a000c17d000200b45838ad70596012c4fa417d800200b46e682b105d200740dc8535185616749c7905109f61edc6c38cf8805b05f4000935905621534957854905d200741539435260a27d44608ad7163614d420183a3093e019c5869055283e523c3828703022614e4310868b0c1e00b4756417d80020ac42a682e9003a4c146e681b90a6a30ac1e0859d02fa4e3a158c00102d20ac46e6853517ce01d41cc816915620ba400e81b917ba0d2c203937d17ed0ac6000816917760e8c29a8169124e0ba400e82a7260a37340dc8bf700ea2fcc5ee854b1a6e097c1e187fd0c463d4caae90550bae03f41588824800305a4174801d06ba0e145588ad715362c1c1d1818520a215740cb8383163624b457e81970a9a1af4a6a800116260a0419293c6870706140e0838315f90e161ae8385168614d42a6818d039a33e41f886a128e21ff42e28cf2870b05a4174801d26fa0d7a1c1c3d305b6239a1bcd05103090d7e29a8b2f17ee152c0e68bf30d421514a3882e30b9e2fb21aec2e9002600721a9c54d161210bc08980451096507c58187fb0f9234da19bc54d066e337466f802907221fea19bc54d0336167482887fb005233ec8278639085e026424e432799ba33ec139819b209e4e3c31c941f0f910a0e2ec8b7482070eec1e08af4817f0a0c08180d3017d06ae08481aa85af0444a4741df8a92390c0ef42d585b613940168310824b07b434f8699024a18ac03480890c3d0a162a2903f09121294034424fa9461ff20f7c445205d079e1658c0483c70e0c1ba947f248103cea1a80f300bd061e1d08537041505e613e83ad27e505a6174822d0039050e2a2810b020a078c0b2803481f70b1456c40dba89e0742067c5b1164d015e5d98be310f62c9a028c41d0ff5008e82a8066803b014400e932700a200740a181c700ae4c14288835d019e03bc1e281fd074e14d4011814501f6228406d852900ce05a427c8c81074a364c13c942082d30f142a681fd1a0231ec671819504f20e8405483270f2903ee5cc814105f1036e077854d27aa156407887fb0ffa4dd4828876b03c627640c340cf81de05e49b380cf01b6079c073809d03dd015e0e380510286007493493050a2200242a680570a6a00241e2854d02d2093c5218893150a0654111822101e203eca47819f09f229ea127c54d032a0c320b4c3c50a9a28245cc830d20c61ddc229814080af2a045c88487190100760a1801d00a2015c0e383c502d213dc1af94350e4e134406683fc82d314d49ea80f106be1c9c0b44057838e093c14281b1078a4c141af93590a9a0e9ca4780f104461dd4828877710c2015c1c0895308423e82142c535260a093c9ac83c5050a552c0788197093618e44988b1b0a6a15349c7837916fa07346744285878a0a249ea4057830a01fa00ec051038e015c00e4169a86a126c24b8169019907a624a8c4d085e047e034848e80af00240e383c50a9a1c6416a843f00ae14d416b954b27aa15640cb80f10ff61ff4a478497083a1dac04d8a8313ee047c6c78353141615248d9405780120b5421f80570a6a418a02bc1391e2d007600483a700ae128c2a28319070a0d7c3508503003a0c4202bc535260a015c1e2854d03d20b5c9ea85592a9603c43fd8197291e026c50481ff0a92426c14285790176047c218884a83d307a483142d78a9a178c6df89ee83d30f142a6830d02fb1ddc0d8845306a1047e08f89f6828701440e38245028607a40be9327260a0d7407783a70a22008c5fb82d7028b03940a2827f062f02842b142d7878e152c0f58bbb165e2fcc5f68279074607ec27c85ca83d30024287835d24d20b5c39384d10a2250d409c81e9019a006ca2e8495082e10bc034848c85af49a428880090a1e4c145fb833705ae523ca0f945d295e1614247852522e60d741d3932507c61b3c1bd924085af) (q (ReplayFast.packedGroup 6 0x30c16780bd18da31a41e4955d1ea64764a3d868d01ea005205ec54d0ab21ff43fd81fd0782552c9ea8d770f5a067405e827a80e3024c2a6853500f215643fd905127320b2c07e80710da22e1c08cd44d23b101c607e8079012600041b0850f01da14d461583c12a9615349cc85590ffa41543fd82a70746234c3828b9917221a3c311955d1096362403891cb202103f687a83db0126153403c82cb27322e141d3931a80f313dc049800101fa04645a884f9169e03bc2128079278a2d5208cd37d023215346408c8509f2065463d8dc523b1046625f854d0da231c463b84f901520f241c08c6e81fb03f408c86d1000250d407784f70282109403c941f022711e423e85bb0225046608c82cb170904961658b8082330b2c084cb8109f204e45bf40fd812603f49ae809301fa1b4429a8001286a03bc9c4876b0d9618840338d490a52168c212807914f103f629a93890ed615349cb937d093e12fc07e806719fd040e16d858081fb019c070c13919e9024e091822d01c2024c3688bba81c308b407e86d1165e048c07e86d101c213dc11680010d962fcc31084f91a922fb4a1a80ef00f2109417340fd8246024a079cbe702722f82076c6c50aa9028ea1a86bd0146438a070c22d01c22c7c59786d105962c9a070c22d01261b4407093990a964d745fb40e18da2037e1168bba814704640704093845a222a001d47b00064762045c2890ab101e60518099291d015e83288d3163d012e1658b3280030004174801d0126004c00083ad05d2007413e931f00020ba400e8013269615441ae872b00020ba400e8013075a09f407280bf05420a54316804b0a924bdc07688e303860424a1a83b300ae171a025c00105d2007400983ad04fa0394150862106ba002c0b48ab100960ba400e800104fa0eb400980e5052a0a84005943506a6171a025cafd15122b1c1cb90c30a01004e004800080170004174801d0016002437e83db20da0eb4072801306ee1802009c3ad04fa039405f817905420a540d58034801700041d682e9003a09f420f800105d2007400985510e564cbc02582e9003a00041d6827d0012039415086210016063403c8dcd011613f48798b8a811714d4045407980160004174801d075a09f407282a10c5a188414d8295017e012c2a880130e56037c2a492f701da0a6403c40df831a14d403f808b831a4e3c5be839904bd002e00082e9003a0eb413e80e50536012c2a880130e56022c6e686a1001613dc87985b9060a0cc2045c00105d200741d6827d01ca0a8431681790096004ca1a84c501164bdc0b883368117002c27d832680970004004800105d200741d6827d01ca0a843168295017e1544009872b0096152497b80ed11c601e60e18109286a0ecc26280578de609ac264404b82d20d7a005c5350a9a4e3c2ac83f316e9000600082e9003a43d4000815300020ba400e86d1009613dc02b80790f92002c55f84f915a60b2c10789f080f34abc2a483af286a184410b81df085a11dc23e840b090a01e403d808909e6095c079866f0d9e1b6492e861e80af015c0058ac705d20074000804b09ee03f400586d10ad6037c04540fda86a0d5c0f681250d8a0c6c03486f50dee0dd4306866b0495022e07e84f901162b4a07ecad115ee070454a40df82720002045ca9703822be202bc04b000205a41c5404b8002002c0b482e9003a1b440258dcd0a6a1a84257943521ea128c281840f1bf23fac0448fe90a86037c2a6808b0ab20f24aae825f0ffa35dc2eb867d08f5012e00580010a6a0ba400e86d102d243d402581b9153e07f42a681030ab2552c3fe905501fa2c2456c8aff0732015c01540fd82060be2025c5350a86037c2a685590ffa1dac82a870500962a747a58ad8809714d42a685590ff641443fe81fd0a860f24025947b23b235dc5678b03152601ac0cf40df8a862a845598465150d022e29a8b09118a2a741dd821880af140418e8592809714d42a685590ff64144a3d91d900d60f243fe876b07320aa42fa834529822a4457c88b500322b32005c00105d2007400584fb09fa012c02b8dcd011615341dd8399083206e409c8ce0811713ec0b482e9003a14d449180fd025a0e6404540578096002c27e84fb09ee0004174801d0732015c2a6818d077610640a98b8901be2de202bc4fb02d20ba400e8057025a13dc0a882af076904b687a8bf480af05a427d84fd00ae14d4174801d011603f41578ba481fb13dc0ec80df17b5022e1de854b0696361c4328e6b26c21edc2d5861510b211d439240579246232c180891c8097002c0ee8001009637342b5404b82d2077400584fb09fa012c27b800105d20074045812d00ae03f40b99355060233d20b9d0f519bd015e27d859d0eea41542d88056825b05445c3405799f6194c02b408b83ba002c27d84fd000205a402584f705d2007404580fd0a8a1a8409683d305b60d5c0f68ef30ed22134142840904ba2dfa096cb750602336a07ec4f70f92337406fc61106ae049490a408b83ba002c27d84fd000205a4025819b0b3a413c3ba863920aa015c2d885c280af2e043e491af0c2254f2025cbe3055e2f82005c00105d2007400581fd0a9a015c0c683bb0a6a0e64018802b271e4e4caa587fd068a03c40cb90551aee14042c5808b01be499ca4981c31bde43d463682cb009629aa06fc0cf26aa) (ReplayFast.packedGroup 6 0x2d40a3854b029231c464f939b272e0f1c3b4849f10b2054e1c08cee828f051c67d40b5845a36ac0779517149e02d451f414985960b24627414799060b14659412581de545c5a88a071b560492077c0ef045a422c1224109877a0e5c0fd87fb0ffa201c42c876b0f7e168410688cf063e15b2077c0ef045a09146d58b87170a04246d840efa0c208b412283df2a2e55d40a38533141628042a584df01de1edc27c8859070228120a3c3b9077a2d9a077c39307be0aa4aba8347140103b61628b3281bf174c5b240db8406129c490400785d2001c00e40bd94ee4e0c54040b5858a29ba051c5b10ff9024e426885520a21cfc110905103fa088c2a381d0800f00040c4800724d20002038c3bb072a15342ac82a900e2242c3fd4071872a15342ac85f51855015ea478b8c802b14dc25f83bb02da08dc0d04007845a000429a801500e2024c5db8b1f141e4d8c5d980df21ea2ef42a583bd01521c3c39285d7000e02f420d40078a962c7c054870f074a156412f87fd0c2a415402b868d000d024e03880150a6a000404980a3016a27f45a88b5726c62d341cc836101b6360427c80fd169d036e3fd85f529822d2a05ac0a3012601c400a8535054e0ba400081c5074a051c05a84f701de259c64180db0d4e0d84076943518d2430c38187050d1618840b486f681df05241748001038a0a9c29a801500e2024c0518147016a13dc1dd83df0a9a15440548195050213e42ae93bd032e0d142418d970d4e0c9494e80ef18cd0526000801500e2024c05181470a9a28fc52280a9032a0a046cb855d277a0c940768a38828f4d4c3688a3a814701c45aa809300e2005429a82a705d200040e280a3016a290c64084f707760f7c2a6855101520a0427c93bd068a321463d81419b2e1a9c07740a380e200049b18c74812701c400a809309b627f2049c071002a14d415382e90002071404980b509b6028a061c3a50ed64154a03820a814713dc51f84f906c2028c51e40b587760e942a681fd0ab24e4caa587fd0ed635dc0a381d0812701c4000809309ee4d8c638836109f2028c6374093874a153403880150a6a15643fe876b20aa082c38181570d16136c43a8a3b016a36d451c4071845a024c58e80c326a6030c1d0809300e2005429a822d21ea119451040c3812601c429a822d018617843fe8d8117ed030e1168093002a136c50f409380e214d41748001038a07f42a685590ff61ff482890550186024c1d188d30e0a4d8c0a083bb0056157414587ad0cfe052418e82d9069d0506310854d0ab21fec8288141170e0f242358f528283194c38e8674812714d40388092822715342ac87fd0ed64154063cf4b0e09030e03885350a9a15643fe90550ff641440fe82e9000207141d188d30e0a024c5c893630d1a2e141dd939300561574145806b03a5024e2a685e50ab101c600a822d000201c40498b2b13f213e459480a501862cba049c09300e200541168001018e286c9b18be321ea09545fa83bd030a2164387863926a1031e27c8a0d174a02f607e8000812701c41168bf3045a005403884f709f2287c5f68001014a50d42618425022501c605e86d100020d8404980710a6a0e8c0638b93170250d4076817116f1031e1d180bd00020d840498071002a14d427c814102a6031c5c6943501da2ddc0b8d0c311a61c143458621242605a6306860703c6022412540c7800213dc063415389f204e450241418da20004501810381fa2dfa061c611018502f6038801514120b5c0a0409380e20f6c989800106c213dc051814080e300540388093017903f630880a50187109453c40bd8da200041b0854d03fa14d405e80c301fa0eec0c2905110b2157411180f102060546985936a820706141d082e9000207144e881d10ed61dc43dc885701da0f848d78ce905161c8a07ec6d105d200041b083a10a9a13dc0e2855119f626bc1e480db0d4e03bc07e87750ed6415417f8d5b20ca46bc06081570d16188419540fda8f6476427781d081df02942f383ff269d036e8ba8e2101b6365a061ca6f150606140e0810314cd02f6174800106c20e842a681fd09ee071427c80a9032a0a0405e80ef077606142ae83e1044601ac06183ff014a42ac076838881df1b440638dcf19e9031e052861114f203bc21680bf275a00d205ec54d0502065436882e900020d841d081fd038a02f41dd81850aba0f84111819700d6030c29f81f2817b04e45364093a1ea01c200cc54d050206541d081fd077606142ae83e1044601ac06180f110aa39bc39f82770f5a08e418e801880e3005405e807100020d840498cf91a16031c0c2409381fa024a096c067092e109467a40fd89f2044400080ed01ea523c29481c119c503d6a478cf2818f07040818ce681870e8483291af0d1a0a2c0e940bda6c60002049c54d09f202a403cca8514f60f241c0407189b600041b084f7150213e40518a7a802b14d4049807900e2005436880bd00962d3205ec54d0ab21ff482a876b0ff607f425f83a51a2631c410587030e0a030c34784b10f5e185c31384811039005603880930a9a14d403c85590ff641440008361002a4df45ab83c92aba51ec353819712222d2c2878260802b4df404984bf00e214d403c800106c20a9c0768c75074e15342ac87fd20aa1dac3fd90510002071483291af074a34f46c985ab018e))))) (q (q (q (ReplayFast.packedGroup 6 0x5603580570096005405a8007018e036c2338007026203c407a80cf0e3a43d400d880328ba03b40c980c881b7119c0cc40c780d6015c025801501e20444063854d01f215140a180db01be088c2d8877481f3001c07c916d019d03e60788007026203d2064cf431ef2059c06440f58a6e07ec00383c923b24f543ba90510ed6415468980f5295a31c417894690e0903d60618cc0819f33ec8458cc680d7015c0258015016a001c63a8be7198a15348458cf900d629cc9cb849f019d01ae035813281db153466081c7032a4b6206fc3c9078a3292064ca6f019231c2069c1c7295a327a067c30119e501ae082810b028601b42048515094e42b202bcb3b0097033c025806b097e015c51140cf80d6012c2a6801501e20eec1bc822280d701ac05fc0b5173501ae05a952500af012c00a80570a9a03c41dd82230eea41443db80bf0982001c5fd405780ae01aa063c0b500ae3cf205fc537065d015e08880148097015c05f804b13f902fe16589fa80af0054078800700ae15341dd82230eea414482a87b7017e031c87a80cf01da041c11e8dd916c1033e00380cf1691031e2a680f10776088c3bb886120a21edc3ba905503fa001c08880c716922d5c5a383930e164dac15687950a6a0bbc38140c7858a2cd205fc0150222037a02bc0b5163e005408880c6802b02fc02b80b5000e034ca2c80151766316463b846700ce538c6384015816a015c0699459270e02fc29b801501ea03e49c493970ed6127c09640f9816a005402b80bf01a603d4a2c800714ea119c0338a6f0ed60faa07ad459270e285c9cb849f291e2f82069c05718ea02fc02b801501a615345399397093e03d2069c057016a2f9a05fc057169a005450180bf292e55ca05fcb8500af015c06984bf017d034e00a80d3292e2ff2069c015146502fe00a8081816a222a02bc04b13f6005602b8467002901ae05a951880af01ac00a805709ee0a8c07e8132800b03e4002406b802a015c27b80bf00d6173202bc0150102015c29b854d0ab21ff482a876b000e15140988d1301824cc424740038792151c0014057970a005402b84f70a8a1734035840901a6122a07ec0a508123afc23c8135093501ae0528409291601ac23c40c7858a2c82040c015016a2cbc180813280af006429a805680d710a403640578a9a15643fe88070f7e06740bf4019816a2eaa00ac0150032015c0358b8118e2001c6609497193e0f140fe945919f61074117806680d701ac00a84f90102001c845948f197d020603584f9002a040c00c406b802a015c2a68273000e15643fe876b20aa01ac6608b8118e20e74063406b802a006402b854d04e615643fe876b0ff621640fe800700d652b462c81870742056c07e81c704f20f14a2c808126d649240d0817c81fb001c00a80570a9a09cc2ac87fb016a054426d8cc680d7001c5b4945902f22e1a02bc0b5000e066a00cc015016a33e400c84f901e900661398007033633e42a685590ffa1dac0038b85295a331200ac50f024607140b4817300ae006407e80ff18020e5c1dd854d295a1da41389051002a157411182cd00d606ac3cb40ffa11645b464140fd8a6e0eec0038c5d28b2318c07f81c711aa13e407e8c5a81ff001c62e945918c60e5c1dd80ff09f2316c0528293068a001c631854d0aa202a40a040ff872e14dc1dd854d000e08cc2ac83450ff617d4a608c568033015c00c80ff0386061207fd08b28b2310a00cc057000e0064a2c8cd3019e07040c2890119710066162800701fe13e41cb85370a9a048c0e281c70032044c084855b02da1da410680c1027e029460d416d872e414400a80b882130e5c29b83bb0a9a07f43fd87fd021241442a3876b0aba06b411140198a6e0062089c007184503fe1cb85370225033e16281c680af001c02b8b4916a21644828885928b2373c5ab40578a6a2cfc0cf80570b2102e61dd854d0aba06e411140578a9a05b42ac84f90246156c25087dd0ebe067c1ca83bb038a001c828855d044601ac05c8279019e516402b40cf83fa06843d682d3034502e60358197024612843ee88230ea60e540e281b901fe033c05c81a10c81033e42c936b019e2d9c5af86fd0e3a1af4052861104c60b0c37885c906fe0bca067cb450ca61a4c4528715019d05b60cf83950ff6201c0c487bf278e137c1a2816c833f001c59b417382d2143c5a1819f02e6422c64041c38776153442c83f682e707140b48b430a1e05cc0cf8c410a6e0eec2a68123295a13e43b4876b20a21ee43fe82c50aba088c26f855b037301ac25087dd03571d4c3af91e4833f001c668817309f2001ca478cca82ff001c6104173872e14dc1dd854d0466552c2ac8345032e1ff43b59211041505a605a800702fe05a40cf81ab21162edca4b82c5178905a605a945902e605a20cfcb2b09f2067a0d5cbcf09f2523c5e6417f816a05c40bf908b17e5067ea478b28833b13045a1419b964e06665e5908b17c506263fe880720aa1efc26f82c51bb22de49aa8b6082ff02d4597417582ea123a0bccdb11701054642c800702a22f2a0b9c0b503d605cc0bc8d8100c223d20bcd08b17e905ce05a8b1c82e3001c5e9416d968a03b41878b3882d3001c5cf414796d629649cd8c5a816b02d4092c201063103be0bf84130f55016e00f817706d2016a05ac28f1ca603bc0928dab045a) (ReplayFast.packedGroup 6 0x3b419480cf00c60224079908b17a503ce194806317e503b600380e506ee0c62070c2ed05de4b2206fc53700d61584aa540db909a2154828873f04463d7425e40d9803e0342067c007019e035e31995130651034625580d8819f001c3b78b42818f039490740c38a7a030a05fd22d0bbd003627b800c817b0eec06f40b982164dd204fc1c719150256143800680170714005408985d20072007c2e9001d0216068827e80f3153c201406187722352010d1d7004101561008400800f001c1188133000d00465978a1f17ee127c2a59396800f0044993800719020064993801080330064003801100aa3ccc0638c851bb236c442684f907de31ea02ac007018e422c5aa404b873a01e200cc0bf000f0154008800706c601841d58f33010a006439393191f7a3c3c7d385350746310c60e82f50e06309c6c4884c8033006404280550022018479983ab06c614d44e48d0b00961524109909b01ae127c8248d0102d61352042c055016a2e9a00cc055003228ba030c0550032004405a8007011202542a6808500c24e6c9cb8769093e41440198727254e1b2c3458621270652cc6534061810a14d40308719172501861d188f10e4e0d8c025849f17120184a2f40858a9a2e449cd80850ed241441f780331a164d7465840958a6a2f3c5958bf327364a9c3b5868b0e321ff49c182550ab6127c02b40898a6a0d8c50d8a810e4e143c98281e50046234c345802f01790186225868b0d4e0182042d397093e340202ac05502720044042805506c6147426e82132136035c26a408580224c140088055010a022404a908b002201540428089012a2e646ec83ef10990256299800716e24e243b4930507de3362044c011260a001c00c8055010a297c0f28a09295a0fbc3b44085816a001c5e9908b165d01e6299816700d5015600c8011016a001c1b1805509f201e41d58f33010a1c9c40d8fbd1e1e3e9c60d8c0f174a30f451683a305d609e42984085816a015427c807909ee00441b184dd1e66001c5f68ccb0a523764426884b056a426a03cc0b500aa13e427b801106c6006400380790e4e4c1435985af010a1644828885928f6365c0cb86a70dea1be430686a50d0613c2042c00709de051a03cc4f91996015c98286b3171613bca56405580220154393850f1fdd01560088533016a05fc982873d0a9615345fb401980224c9c0089359188200648458b428033006400880b5000e01542a684f706c64c145b88cd919a20f2427c8307199501565e7836309f22f3404282df0352015200cc011260a0044993801880d71534127855880c31594381401980224d6400880190a1e0d8c2b381b30d8a0f2c9f480a10296133200cc0190a9a07f4035850f00220d8c29a8089079202540308b3f00f22ce204ac54d0a6a00441e6914106ea36146ba40618ab201847da408980321534035850f00220d8c29a85591f6a1ff4a5a8b9880d7004429a800700d60e8c04488a119b22dc419e8cbc811315342878363079a45041b987df0ab21fec1c48cd880f30b441cd8dd9109a1eb413c8b3480ab064c02a857a80d702d40b8405788ae2ca2025c54d0996100a00dc50f084a53d412040158a96012a008c06b003600542a481ff016a01e400a81ff063202d400a801b00ae01ac53980110dfa15240ff8921095202242bc850d084a0d9c27080d7013d022629a8be70a9a33e41298cf2802301ac00d80150a9207fc05a801100f3248432884a921ea07a2008c7fb20a201ac02b80b500f24df4008406b80ae00540ff800701123164035884d012901ae0358057016a02245d98c770792006c51d938720a20c34111944d1895025618c8dd918e1022600a81ff0632001c05a80150036015c9c3806b0172022404a85350ab6127c070813919de32fc064c0231bb1025629a855b093e03ca044c7fb20a221640448dcf0ffa41545e585351bb2234c04a8be281131ff482a87fb20a202e49c3854917d2331c18685351bb2234c6528cfb0d1605ec28b84d709b203bc25284110112118205cca1714ea008c29a85d511a60256345916e80d701ac02b801503fe001c6628cff0632019c4708cf880d702d45f3805780ae0b0400a405780ae02d40358095017245b40638553190102e68b68bba812b02d402b806b012a02e42a680070a6a0b242ad849f042a1dd482a8c050a0218840648dd9180103260e38c5b0c22484a063c00718c102e65db8bbd0a66360420d8139177502560358057016a1fec3fe880720aa1efc04a83990a6a1c0c280862120a215341dd8223000e0e6409793c700ae00542a484891b5e0c247cf40958ffa41540038bb11bb22eda035c0570036005405a81c5141e28fc2a680b9148a025469b84f900d628f205cca3f0a6615340038a3709da02546c0855b09f2376442690c31b3a414405c4095800e23f451b40578596015c8b68079803628ca02bc01503fe0c6404a8057077615340fe8395003600542a481c5000e14d4287807902721074033809b0f6e1fec4268579278e156c280858b0c420a44145848f09121e5407480bb1b5e105c17784310b76214452c40798a9a001c52f8a8107ce376427c884d10b201e204ac01b146902068618dd880d707fc2a4892109521bf42bc86bd012a193a02bc01b0101012e1de82a88037005468a83750be605ac10980e31ade4d1c09e809f0255)) (q (ReplayFast.packedGroup 6 0x7406c8cd901c30e9429a854d1e6a1da43b8905110ae088c15980f10b9903662a681cd01a7007468540c7878a003c0448063003a031c5b9858d00ae2e4a063c1ff26b2010c31080950632019204ac01d19b1019629a801d0b1a019467d4063800a007458d40578632080c1c68143047500ce1c985188023038c879400f803a003c01981c7179228442a5807d154616345e28011164200245d7830105ba2f0a008c033001e00740e3807d154616345e28a110022005c5e183d10b5a023c40387bf06762f043938503015e3cb2019c00f0022018c03e80890a6a2c7403b854b078e031c0048057060202540198e1927362ec2019c54b0ed2216438786390065025604a82dd1555015e03b80c70a96034c0e68bb7179e0b7409c805681a7034c55240c780ee152c29a89e314263cd40e6876b14361ff4180855909fa286203bc01d14422acc5ea8f350b1a1dac5fa87fd060216b45f74063801e01dc008953500c501de0ff800f00fa02244f18a130b1a0c6450d400f8022003c004801d087e00cc708834123e900ce21f849b092a08140418120803718cc75f400f802201dc0638033038e003c06c8b61097e006c0048007031e2b840ae87271ef103660e38009000e16348458a8c818700740798b668067031c03b85350a9a00441e2803301ee418c26587750eee127c3b5886101860364387863900fa02240c780db0592054c3938f791eae075409340d9803a2e4c68184bf273633ec1918c828187415427d80890012001c0618dd9151d031e03b80d90022002400380c681b3007404481e480ef004403b80d901c203b44bd9535189e04e403c849f194d03b606481c680a3014401440e1802201dc06c83c90a9207fc2a680330eee2184387863901bf0824a7b81e881b7507c58540d9803a03640e38cb30b1a00240038ae681b3007401990510ff602fc06c8b150b5a04e468140d98a9a007469b80d782720e3a03bc01100ee02fc063c3c90a6a0be4059c13913dd01de00e8a83017e02244fb858d14c1006600e85370a662e4a008c01d003201dc1608009177608c40088bec80ef00645f9807d01120fec5584019811201dc00c80b312fe002462980c700f2127c1188caa818f0064004800715ca071c2c68cb08173071c56e858d193d02ce00c8087803a32d200cc53500ee00cc3bb886100324dac31c80f71c421a9c83184f701660c6424d8087040a0482059d06300661ddc43083c50a9a01f41c081b0803301dc01990510ff6007400c85370a662e6468580c7163616b468282650665006600e90630996127c6828231003a342c1a88009003102961188b8c80ef297c03b8009000e27d42c68a8106324e342818a7b09fa37ea03bca85003b45b405984db003a09140448bd30172022400e81c700ee0ee40fe854d012e06345b885350732072461586bd04da0f5c66884fb005200ac9c9954b0f6a0d14155819703ea0dba04bc00515e101de00e8245260a1bf403b800501122f2c574854d0d7a0a8c66081cd16d215fc97b809680ef007498280770016331203bc01d260a0224004800715d100768b680b309b602cca87801d00ee029429b8e09077206345e3401d81660a8c03b82e9260a007203bc077014a02cc15180d58b1a2e4205cd3050b6d02968b680a500ee001454d908b05462c4a052c0b90012001c05240d3a1162ab205cd16d260a02e40048007160d02e60028b0681674c14059407784da45b435e80b9000a0ba403b80978a92038c0ff8043012e122c73291512a4501de05c85490dfa01da067c9ed0b1a29ba012c025000d031e85a8006817f1dbc00340b9a60a45b4059d37d0b6d02964fa82cb15ad025e245814f124102560038aa0812717b4032407d8012001a009c01313d50096049816b039601f401280d4812712ec059837b0762084425a904880fb05dc0b581cb012e0552037c3cd0caa0fa441083fd06ea163c8fb40178c221df42048513002e11dc03e80bb21e5016e9d08249035e016a031c2c7173501869c494ad190501160df8359017e471a020c2010a8a045c02284a30a0609440da87c0803f001400081c72a6a007a01ad53501f500be57382bb1519007e1628aca800b001c00283a906c60f8c1be80e5054212cc14d8145003e022499a4005800e031c002401d99f2422c6624005800e021401780048037071c8458c9e800b001c06b80ed0036018c2a680cf0a6e02540918005003a1562002c3a50a9a07ec3fd87fd20a21dac06994371a7a0f14020854704420014111401d99f213e4679401b800e031c031809300360072017c0d90499006e067851d014a037c21b800701ae048c03780e109421f8c859802f2116030c044857500363362017c437038a13fa00ec093000e035c03180cf005e018401a908b003a308201ac00701ae0214067854d0a6e022466886bd017238bc01a80a107760cd406d870680c3342c294908b03063362017c0cf00c6001c06b809301ca03841cb85370aa21c241388d9d00c21cac2af906529f213dc34584b70c423404247802f0a4a0d141aa40e1838e422c658406f877615340678537000e156c03781f91841024e00380d700c612bca8986210776033c1cb854d0a6e07ec0e291af084e213404980e120a21eb411182ab1825037e1dd83970a9a14dc154834501bd03ce0e3908b1965018e00380c7000e) (q (ReplayFast.packedGroup 6 0x2b940078023000e199c05a8ae4804700d40114045816a2b241658adc806b048c003807d15c9008e0118007001e294c017c245003a00141c38add0c7200ba018c00700fa27a2011c007001e00945724011810e001e0078201063200c40038035001e0374008802302460f1c2a5824500a213ec27e800900aa07ec79a839d0ed221641c08c79008a09e41df8ce080ab13f427d805480a300c4003800f01ba14d401181230022152c12285590ffa1dac79a80090b1a0b1c5a84035801e080418c800f000e00c406e80230022091401a854b011600a42d681c5078e01fc680842b1e6900d600780070062037412287fd0ed63cd406a4031801e080418c80070046048c01880110a96003c1228035006e16b401480090292014202ac139171100de3fe88070ed61efc79a85bf0b1a2e0201ac023024600240b04031801e049400380110a9600d401480230b5a0f1c00782450062010c31c803710c61efc2df8051827233ba021c201092a10c401e4031803a001c0e2800f006213dc0d881bb283e523c4b484250e0219942f58115080900c6008854b006200d600781250022152c1e387fb10b21c3c31c800f040200d424d811b007b12542a482090af210bc29780bb0952047a01ac011001e091400388070f7e16fc2c68cf88047001c0e28011078e152c00782450402008c06e950d0a6a0c640198f350ed21dac42c87fd0e1e156431c941f13dd00ce2c68a068047008c0038011078e152c0078245006a00cc1c384690c7200dc42e886110c61dac3da87bf1e6a00a42df8b80806700d40118007038a00441e3854b001e091417482010632063c1b580331ef204a44f740358046001c0e28011078e152c00782450402012418c80b30067071406785350451008e00380110a96003c122820100460374a86831914123cd43b587fd0b81008e0038011078e152c00782450402008c29b8f351c121dac3fe8029063233e2011c023001e001c00883c7048a28241c38639006e218c3df85bf1709008e0038011078e152c00782450402012418c8a810a6600cc539400780a2001c007820100461c9c19085d107f9001e01180070086048c008854b001e091401a80090272422c56982dd161500d601180070086003c01a80110a96091454b8139152a127c01e4023800e00d4007824504020c640118a9a8087014401a800f048a0804a868043000f0144003800e80a30144164803500c6003c12282011526422c02a406380a2048c03e4051806a00441e3800f048a080400f8051070e18e401b885d20aa376402a82bb153611a454b405586322c0a028c00f048a00d400f820100872784845831913e100d600780dd006a00441e3800f048a080401283190592152c5818dd91b62213412d87c8802f174400b849b013601540748164806b00d406e800e806b003c024802513da00242d94011806a048c00782450022163400e820100120c641638c82806b00d400782450022163400e81252a1a2a0a01ac043001e09140088035001e091400885350b1a015c00e8cfb08662e4a021c00f01ba010c007801d009254d452a4043803a003c0248a84806b14d400e8a0b086629d2008c00f048a080400e8011003e2a7484583191629001e3338006803f001403e4011801e007405f80dd16120b142be400f803a003c002801f006a071c5e48aa30a96004459085371e6a1dac3fe80290ab22f1418083d08023007c00e80351792152c00780051546071c9ac8bc104ea0cec1a687bd0f6a00a45e2801107a200aa01ac03500ae003a01ac043006a152c00f800f000a02240288063179e073459140638a6a152c2c68b2b089e1dac3fe855907162fca028d35900a22f3c5e584fb073217b412f4051a6b214d41e3858d01262f8a021c035003e003c0448057000a2a941e3854b155a37646d8884d04b6076201ac01f001e0014044801d17aa2acc2c6805717e9007e007801f006a015c29a8043038e16341cf80670ed6415470c87050bda2d82021c005038e015c03388e115c100d600f81c7001e001400e8ae70a6a0e7c2c68cb3006a2d9c0ae806b06020f7201ac01d003e071c007800515ce1634659854d26b202f4652834d005613f40088cac803f003c0448035003e010c02b854d039a14d40288063083a1fec2d2855880c713bc79a40518a9a073429a80670ed63864668404380ae153400280890086014457680a9032a373a028c3c503fa00148458067083a0bc409c94db052e2b4a021c00501122bc40028023a1162c4a00fc035001e022400f806300ae1534011804300a22db2021c5350a9a163409c841d17121fec2e240238a6a4d6402195350c42008c8b5825f0e0a13ec6ce8cc0804714d41cf802280c700d4007801f011201945b8935900c60e64662406580ae16341cf80631721007e0448097003e015c032401f800a02245479359003e2ba204bc005012e01941608a9a80cb00141cf806301922a5a031c53500861884011c0230e0900d61e2800f0112018c01a80650a9a07340c683a50a6a001400e80c701c2331c39383f4818f0074669815d01ae01aa032c005003a2bcc8458b150a8a0c0404d8246806b003c03183c5011200d402b801d00ca2dcc2c68b9280cb00749ac9535008618840328cc7058a318a01ac005003a2a74002801d26b200d45844063801e02240638063078a) (ReplayFast.packedGroup 6 0x76009801900160024277939a8013002c00c854b003a07340098009000631741808c5b014616b200ec0190016004c2a58009003e005c001800715960b740168aea8027002c29b80190a96007c0018013039a296c2a2830109d62962005c0190012005c003800300160a9c46e8b49004a01e400e40258006002c4ff8017000e127c32a941f16d500769168b228033002400f80170006002c003801d14c22dcc5798c6327361dac3fe86550b5a507c66640178006005c002854b002a00640048c6105ba0c0466540198006297a00bc015000a152c0018cd1039a007c01840158006002c5b8400f803e2bc2002c095000700540039353002a015c00780171e6a1dac0018015000a001c00c82d700ce4c0c0ec4019800e007416b8596802f005402b800f211600540028b12801f000c00a801709fa13ec02b800b001e001a00bc015000a002c0039353153500560018007003e005400b8025005200ec004908b0a96001c0158d73003200f2015cad305ba195406d40298006007c00a8017004a14dc2a5800b0052151418082e30ffa156c24f804100ce2fb2014d08b000e2c4c79a876b00ce06c4a4a8074804b005c001801f002a422c004802500523cd46b9877110ae46bc31091f50056026c43b89ee80570c04308914b14dd00a6003803b13e1009684589f51e6a1dc442b91af0c4247d40224017802a007c001800b000e005c0128139005213ec27e803b171100a604d800b152a13e424f8a97006a4a6454340258016009427d8029046213f45c5402980162e42012c00b1535005e001801f0016278427e80330462281200ac01f0006001c00a908b002e00ec00e80d6802f00740698301163613f46824015801600747d08a9d09fa0292007c2d71711000e003801700060054014854b001e07ec29b839d0ab21fec3fe876b1e6a12f4a5680c1004a0f0c1688f530f5a18e413b88db00a100960029303154d003e01480150006005c0058007001e00941e193030a6a0e7c12f8f530c4218e421e8b2e804b002ca868b24801f14d400b8005000600a400a802f0a960f0c01283490056001c1ec810d044e002c1cf85590ffa00dc82a85450946140c00787028057002c0158b26804b002c0128a92805f152c0058b75077a0096012802a8053005400b800700524c0c02b80648053005c00a8005000e00749818ab2802b005429a85a8802b15340018017000a002c00e80150a6e0e74025806b0ab205743fe85b11629005600e8a9d1e8e2df2001c0170246001c15380290a9600540fd8537073a15643fd87fd0ed63cd425e9297295a03040b18159000600bca868051800a2ab42a28174805f001c153812303f614dc1ce87fb0ffa1dac25e929702c605640018f35000a023419c8aa88007414400140158052005c00a802f2a1a01441ac854b001614d42c6839f0ab22cac3fe90550e061a2c597872720d50146002800b000e4c0c543402f800e005402a8028802b005402b8016802b00a42a58017000a14d400a802f0ab100a600b805700520e7429b8017000e01440ae806b011a0192028c005003a2c54025808d156500a600b80570051005e028854b002e007c0058535073e15643fe90550e061a2c25185450a06415c81f805d0316080c18c4051802e007c00580510a6e128c28185450a461ff42ac854d008201da028c00b003a2d1200cc72700dd005e00b854b0032002c00b8db1167d00be00580371525005e028800b000e00740f28029003e006400b854d0ed61dc43fe88570a3e00bc24f846d292a1aca028c0510a960064028800b0a6a007c00a806117020db45c840619b62014600f8029000e006400b854d0ee2215c0178d8300c900be00e85a68053002c00e8b930b1a007c54e4025869a148200cc009003e002c29b85590ffa1dac79a9297295a0dac9cc8ad2802b0e4c0058015069a2a2200bc009003e002c00c801d1e6a01844fb400b800e00949a9802f0016005c6104025804a001c0088017005e002c014876f00a20b2c63040518582018a014c2c1002e00bc0058095005200bc005801717a500a62a58017005e002c6628cd1005201443fd4063805e002c00b876f012a001c5098a5b146e14cc27d8070802f005c0314065803a16345fa4063805e07fc18c858d188101561ac85350a961564a6087fa80a315241f7884b013610c42bc84b8808b0c64540403d838a15aa017c017005d00d629a8007079251342fe403180022bc2017c0bf15890096116800680470ec40ff8da30caa09f41e98473211a09a405880910539005e00380118caa07fc24d811d0079003e34587c0800f001c00782450402004400b8023038a0c6406280c30a96009479a876b0ffa0cfc2ac40258046003c1008319002e001c122858d16c1008e00782010632005c003800f048a008ca868009016a2a348458ae08047001c0078023024600240224023802e001c007802f0061005e008800f0402152400b800f004603740088025000e091429a80b907260d3401a833f002900d6003800f048a00742c68cb28047003c06e8007001e012401289e915ba0024a8e4011801e0804008854b004600d418c8007001e091402887fd0ed63cd45b24051800e00a46584035806a003c06e80490012053201ac00f0046037402480110a96001c1228201149616fc3de87b500520c645274023800e)))) (q (q (ReplayFast.packedGroup 6 0xb60918ee7009a441c055401d8e52006200dc01d00a100660019327002303240088019000643d4017835b024602ec005804300ca011402a802b009e530429e8769109a4fb417b94368033000c091800b006a0194046801106b6143c87a8037003253043b4884d030a50dc832806102ae1a2c00d80ef25dd0046032804b00b6000c01d81230176002c02180110092015409180bb00620174170802c806300c404080b680b7012c03281230176002c046803500ee006402d80a3295a1da482891d901e21244001406580ce4d34032406780ce08b4034c1f11865019e394806580064c9c11680c880bf079c619405d816a422c0524025804a015a02dc03b0005002e091800a809f0f240d2404b9bca013a024c093011602c2020c0d3009500a638f8234804b023c012400d801a11fc0124001801200040028090800300a40048207038a000c38c80750002027c02d80871d621da482881188003153c0048207061a1dd43b58d3d286e3ac40608001296e021a014c009000600a40488009000e01da014c00900ee0b2c04390b70091007e23e801f004b3744014402386ca3bea000c00100ce01f40b380a8800300040128032800f001c87a800900ba01d4011803b00f1008e0048399106602d41ef804107a609f40118d8501ca00ca02ec00721ea00bc70d803b0059016ea5f8032809f45b40014043808601dc1cb803280870e4c1ce8034808301dc1658086807f0f040fe87ad04ee087201bc00900b5007e06e80e101be038c78f401786da000a002c003000a152409c82010136010c2bc852f0c8e1934254806900be01b41124005a74602140278201002e007c18c8004803f422c03384cf016d005e042804f245a10ec00b80bd003e02e401f8096802f021400b8073009e0b1c03580c3006e0194168834926ae010402e406b810a0e7c03f83cf00e6013c10d8201075218cc2c4833510ee01ac065818f004e12ac04e80a704860a8406d8057007a030406b408580e6015203fc01700e608b4024804f274601cc03f8067011201c41708041015101fe9d1822d00e60804015807f0632016a03fc0c71ad901ae0db829e8093027c1648076804b057c03c401d858e012a00bc025009201fc012950d010a043c42d8073009e005c00e806700e201ac234834705a24d5c054401d9ada007405b84cf08d200c203fc0252a1a0214087885b04de07840674017806602d403e801706960edc234851b00f10096027802500e601fc10093a3017e0c6426780b280e7028403980092a1e28ca050cd4b00e702ec03980bb009e028406880bd26a601aa068c0bb021e216ca86804f019a028405d810f10b654340918085019e0404068922d08d2007c28d809681a3080400e83190a360012050c0bb2a1a048c042804f01420b1406140a181760404a868123010a043c42d80a10f721dac1008319058a00dc6c7805c81430b1405040bb8012003a036c4150959016e03b80d90069013e9d080bb035e143c0fb81f3009e04540b780d1039e046c036805b2a2e4dca05dc1af0a1e545c05d85c90a12003c6d5933d035e02ec28785c90a12032205dc6d90a1e15a499e95171b56032400740858a4e02ea039c085021e35846ea837d036e06f4039943d027503963b4944281c703842218f2a81c3037406f845908823c8206fc45d08b607ba06ec4472052117c224902a807f1a4c168834905f900de5aa803f006d036e01580dd0089035e0ae87a101ad036684580a281af0b440ae82fa8117022c004908b012102860308d8700c902762559377014e0dcc14e4021810a075c943809d01420c5c06b85870b2a0b9407393770766008206bc1d701ae4a1c05081d701ca160c06c848b07f20cb420b40d9a50e02840428525085e10d427a40d781ca0ddc0d385c701ca1234962904280030004a7040d5800215c2069c0010ae5033e00094ce819b00049f740c9800250fa063c001234103160008aae8187000456a40bf800229a205ec00115c502ee0008a708173000464b40b780022dea05ac001197502ce0008a7e816300045f840a980022c42052c00119c9028e0008cf6812f0004657409580023422049c001165902460008bd0811b00045f2408b80022872044c0011609021e0008c5e80ff000452e407d80022bba03cc001199d01de0008cc280eb000466b407180022bea037c001163101ae0008b1680cf000454c4065800231aa031c001177101860008c7280bb000463f405780022b0a02ac001183d01460008c1080970004601404580022ea201ec001185100de0008b52806b00045c1403380022dba018c001171d00be0008c46805b000461f402b80022d02014c0011871009600089f2803f00045b1401d80022e5200cc00119f9005e0008dd119a900460008b9719d6335c1708d0880170f94287805b0002152462281390a1e07fc00880df0136002c2978579095203343068d7f017610c42f8400d889a003400b845508a2409200bc45d1fcd00560008c308027004c0008c50802700045388a41058a2942007c0011461002e0008cf1059232a2004c001016d001e000913e800b00046834003988a0006001801f0001000e003800b001e00142a580130012000c0e6805719a1003e001800e8027001c00a800ba6a600260038017245a004c00580190a96002416e80170006001c00e802d1799) (ReplayFast.packedGroup 4 0xc91680190026000c234800a8033000c00583d50c66216c1f68115047e0642005c0030052048c1b68007800a02ec0078007005645b40058095014601e46b980328017002c000801900f9002e845802a800f001c007800b003e0222003c00f00161dbc0034033803202a2018c371261900b60208014805354440074027803e015a003c00f0596018c00380c28003000401940258e12012c56340238caa4c1a00fc015000e011200ec34900790036011800d019a00747d9801f004d0036152800c80470f9400c401d8246006400e401f9e7204bc01c8f4e803b02ec1b2400d803a007c00681231ba2009405d8022804f3ecc09b8efa803b0074283859b0039007e091800d015d007600c80cc801b00349a68018801b003428780271dc200748e594b1003d007600e806900be09f4287800d004e3b8401482bd06f60dc414d802d214a0062016d277258a08ac0c08361062500a6249801f015a4b6a013c01d00d2017c0068019024600b40138029057243e2014c12300be01a413e940b00524be2016c07b015600a602990a4804f09f415f82bd0606108a006c123005a00c400e80190a1e150401380eb00b2017c24485690cda0032013c123005a00c400c850f00ca00d40138083013215a424a8029003d00d62a09149013614e2018c04d25f1)) (q (ReplayFast.packedGroup 3 0xbc0098054800f001c02b8005008a00f400a8047005d001e0018001001e008424c802c8003000c00580010a760004116801a8003000c00593270006002c00080090e4e0adc00b4001801a00ac004800700020e74001800b00360f3422787690e4e208400e8045007a035401f400d8006002c393881b0ede006a005c00d0022002c0138002800f001c00280c4800f00940034017800618cca68833504b200c2003c00700de002403e800306da01c400b8769109a3764054854504ba0b040154017801201f41cf800320a206848ec919104ee03c401180bc800f000c0918089000e0b2401d80bc8027153c10f400b802e) (q (ReplayFast.packedGroup 1 0x12c003400ba86a00241ab82db261e10e2004c005001200b2002c71906da4c74000800f26b24c9c02b8005005500260009353001d00160028045007a) (ReplayFast.packedGroup 0 0x6141c00040038b36000600180090002003c2cc80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34150 : (runProg 6 (evenMask 217) (s34150,get4 s34150 0) p34150).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h43 h56 h62 h64 h80 h84 h102 h103 h104 h107 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u103 Z2419 103) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34150 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4756,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1734 u38 38),(R (R Z5320 u20 20) u84 84),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6328 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z4885 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5490 u56 56),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u113 Z2921 113),Z6544,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z328,Z4188,Z328,Z328⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨(R u107 Z2270 107),(R Z5770 u56 56),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z501,(R Z4406 u56 56),Z501,Z501⟩,⟨(R u93 Z1492 93),Z5141,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6118,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,(R (R Z7296 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3817,(R Z7742 u104 104),(R u65 Z22 65)⟩,⟨(R Z747 u16 16),Z4783,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1789 u43 43),(R (R (R Z5348 u20 20) u56 56) u84 84),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2734,Z6366,Z2734,Z2734⟩⟩,⟨⟨Z178,Z4054,Z178,Z178⟩,⟨(R Z1145 u88 88),Z4922,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z5537,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u124 Z2988 124),Z6584,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z347,Z4216,Z347,Z347⟩,⟨Z1368,Z5059,Z1368,Z1368⟩,⟨(R u45 Z2302 45),Z5986,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3297 124),Z6850,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z534 u43 43),Z4471,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u29 Z1508 29),(R (R Z5196 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,Z6178,Z2522,Z2522⟩,⟨Z3566,(R (R Z7404 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,(R Z7829 u64 64),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,(R (R (R Z5399 u20 20) u56 56) u84 84),Z1823,Z1823⟩,⟨(R (R Z2811 u39 39) u56 56),Z6410,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z247,(R Z4105 u56 56),Z247,Z247⟩,⟨(R Z1198 u88 88),(R (R Z4945 u20 20) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2164,Z5601,Z2164,Z2164⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z6624 u104 104),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4267 u20 20) u84 84),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1411,(R (R Z5083 u20 20) u84 84),Z1411,Z1411⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6022,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3339,(R (R Z6944 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u107 Z558 107),(R Z4576 u56 56),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1565 29),Z5224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R (R Z6233 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R Z959 u20 20),Z4837,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1840,(R Z5439 u56 56),Z1840,Z1840⟩,⟨(R u103 Z2832 103),Z6494,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z287,Z4140,Z287,Z287⟩,⟨(R u93 Z1292 93),Z4972,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u107 Z2219 107),Z5665,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u124 Z3090 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨(R u124 Z1455 124),Z5108,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2473,Z6066,Z2473,Z2473⟩,⟨Z3424,(R Z7180 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z594,Z4733,Z594,Z594⟩,⟨(R (R Z1629 u16 16) u64 64),Z5258,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3691,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7533,(R u1 Z8 1)⟩,⟨(R Z692 u16 16),(R Z4764 u56 56),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u102 Z1749 102),(R (R Z5327 u20 20) u84 84),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2660,(R (R Z6336 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z130 65),Z4010,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1098 24),(R (R Z4905 u20 20) u84 84),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5514,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨Z2942,Z6554,Z2942,Z2942⟩⟩,⟨⟨Z332,Z4194,Z332,Z332⟩,⟨Z1349,Z5011,Z1349,Z1349⟩,⟨(R u107 Z2275 107),Z5846,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3211,(R (R Z6791 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z505,Z4420,Z505,Z505⟩,⟨(R u93 Z1496 93),Z5150,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z6138 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,(R (R Z7300 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7769 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z4787 u20 20) u84 84),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u103 Z1798 103),(R (R Z5358 u20 20) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u102 Z2763 102),Z6378,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z189,Z4063,Z189,Z189⟩,⟨(R u24 Z1149 24),Z4926,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u107 Z2121 107) 109),Z5546,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z3012,Z6596,Z3012,Z3012⟩⟩,⟨⟨Z357,(R Z4238 u56 56),Z357,Z357⟩,⟨Z1380,Z5063,Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3309 124),(R (R Z6862 u64 64) u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u107 Z542 107),Z4510,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1528 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),Z6192,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3582,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),Z4814,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨Z2817,(R Z6420 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z261,Z4119,Z261,Z261⟩,⟨(R u24 Z1209 24),Z4952,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2176,Z5610,Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z6638,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4276 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1416,Z5089,Z1416,Z1416⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6030,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3357,(R (R Z7015 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z568,(R Z4657 u56 56),Z568,Z568⟩,⟨(R u29 Z1569 29),Z5234,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),Z6242,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R (R Z7451 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z4844,Z980,Z980⟩,⟨Z1852,Z5447,Z1852,Z1852⟩,⟨Z2868,(R Z6504 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u102 Z291 102),Z4147,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1307,Z4980,Z1307,Z1307⟩,⟨(R u107 Z2231 107),Z5692,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u124 Z3095 124),(R Z6747 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨(R u29 Z1471 29),Z5116,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6074,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3451,(R (R Z7192 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z605,Z4737,Z605,Z605⟩,⟨(R (R Z1656 u80 80) u88 88),Z5267,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3725,(R (R Z7470 u16 16) u80 80),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,Z7581,(R u1 Z12 1)⟩,⟨(R Z718 u80 80),Z4770,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1755 102),(R (R Z5335 u20 20) u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 Z2671 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z162 u20 20),Z4031,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u24 Z1108 24),Z4909,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5521,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u62 Z2964 62),(R Z6566 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u103 Z336 103),Z4200,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1355,Z5037,Z1355,Z1355⟩,⟨Z2281,Z5958,Z2281,Z2281⟩,⟨(R Z3237 u61 61),(R Z6817 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨Z1500,(R Z5174 u56 56),Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,Z7323,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,(R Z7781 u64 64),(R u65 Z30 65)⟩,⟨Z830,(R (R Z4794 u20 20) u84 84),Z830,Z830⟩,⟨(R u107 (R u103 Z1809 103) 107),(R (R Z5368 u20 20) u84 84),(R u107 (R u103 Z1809 103) 107),(R u107 (R u103 Z1809 103) 107)⟩,⟨Z2773,Z6388,Z2773,Z2773⟩⟩,⟨⟨(R Z193 u84 84),Z4070,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1155 24),(R Z4933 u56 56),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2146,(R Z5568 u56 56),Z2146,Z2146⟩,⟨(R (R Z3023 u43 43) u60 60),(R Z6606 u104 104),(R (R Z3023 u43 43) u60 60),(R (R Z3023 u43 43) u60 60)⟩⟩,⟨⟨(R u24 Z365 24),Z4252,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1395,Z5072,Z1395,Z1395⟩,⟨Z2329,Z6004,Z2329,Z2329⟩,⟨Z3321,(R Z6880 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z547 107),Z4527,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1534 93),Z5209,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),Z6200,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3595,(R (R Z7435 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,Z4821,Z928,Z928⟩,⟨Z1831,Z5426,Z1831,Z1831⟩,⟨(R u103 Z2821 103),Z6428,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z276,(R (R Z4126 u20 20) u84 84),Z276,Z276⟩,⟨(R u29 Z1255 29),Z4956,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,(R Z5634 u56 56),Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R Z6652 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4295 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5095,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2435,(R (R Z6042 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3375,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z575,Z4669,Z575,Z575⟩,⟨(R u93 Z1583 93),Z5242,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2577 49),Z6260,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3645,(R (R Z7455 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3987 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z985 u84 84),Z4854,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1859,Z5457,Z1859,Z1859⟩,⟨(R Z2888 u88 88),Z6520,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z300,Z4161,Z300,Z300⟩,⟨Z1317,(R Z4987 u56 56),Z1317,Z1317⟩,⟨(R (R u107 Z2238 107) u111 111),Z5712,(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,⟨(R u124 Z3099 124),Z6766,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z491,Z4374,Z491,Z491⟩,⟨(R u93 Z1484 93),(R Z5123 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),Z6088,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,(R (R Z7196 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z613 u80 80),Z4744,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5293,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3733,(R (R Z7477 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R (R Z7711 u64 64) u104 104),(R u1 Z18 1)⟩,⟨Z722,Z4774,Z722,Z722⟩,⟨Z1765,(R (R Z5341 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2688 49),Z6358,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4036 u56 56),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1140,Z4916,Z1140,Z1140⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z5528 u56 56),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u124 Z2976 124),Z6573,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z343,Z4207,Z343,Z343⟩,⟨Z1359,Z5050,Z1359,Z1359⟩,⟨(R u124 Z2285 124),Z5974,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3261 u111 111),Z6842,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z513,(R Z4455 u56 56),Z513,Z513⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5189 u56 56),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2517 113),Z6164,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3546,(R (R Z7376 u64 64) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3850,(R (R Z7802 u64 64) u104 104),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4801,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,(R (R Z5377 u20 20) u84 84),Z1819,Z1819⟩,⟨Z2787,(R Z6397 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),Z4075,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1194,(R (R Z4939 u20 20) u84 84),Z1194,Z1194⟩,⟨Z2156,Z5591,Z2156,Z2156⟩,⟨(R u124 Z3029 124),(R Z6616 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z380,(R (R Z4261 u20 20) u84 84),Z380,Z380⟩,⟨Z1407,(R (R Z5076 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6014,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3326,(R (R Z6935 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z554 107),Z4552,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1555 29),Z5217,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z6208,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,(R (R Z7439 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z933 u84 84),Z4828,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1835,Z5432,Z1835,Z1835⟩,⟨Z2828,Z6438,Z2828,Z2828⟩⟩,⟨⟨(R u102 Z283 102),Z4135,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1278,Z4965,Z1278,Z1278⟩,⟨Z2186,(R Z5649 u56 56),Z2186,Z2186⟩,⟨(R u124 Z3085 124),Z6676,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z465,(R (R Z4311 u20 20) u84 84),Z465,Z465⟩,⟨(R u124 Z1446 124),Z5102,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6052,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3388,(R Z7144 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z585,(R Z4696 u56 56),Z585,Z585⟩,⟨(R u93 Z1593 93),Z5248,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z6282,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3656,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4863,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u104 104),Z5466,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6538 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z314,(R Z4174 u56 56),Z314,Z314⟩,⟨Z1327,Z4995,Z1327,Z1327⟩,⟨Z2253,(R Z5734 u56 56),Z2253,Z2253⟩,⟨(R u124 Z3103 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z497,Z4384,Z497,Z497⟩,⟨(R u93 Z1488 93),Z5131,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),Z6106,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3467,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z617 u80 80),Z4751,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5313 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R (R Z6321 u16 16) u80 80),Z2628,Z2628⟩,⟨Z3756,(R (R Z7484 u16 16) u80 80),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7497,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4757,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1735 u38 38),(R (R Z5322 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6330 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z4888,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),Z5493,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z329,(R (R Z4190 u20 20) u84 84),Z329,Z329⟩,⟨Z1344,Z5005,Z1344,Z1344⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5773,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6786 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z502,(R Z4407 u56 56),Z502,Z502⟩,⟨(R u93 Z1493 93),Z5143,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6130,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R (R Z7297 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3818,(R (R Z7747 u64 64) u104 104),(R u65 Z23 65)⟩,⟨(R Z748 u16 16),(R (R Z4784 u20 20) u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1791 u39 39) u43 43),(R (R Z5351 u20 20) u84 84),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨(R u62 Z2743 62),Z6368,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z182,Z4055,Z182,Z182⟩,⟨Z1146,Z4923,Z1146,Z1146⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z5538 u56 56),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨Z2992,Z6586,Z2992,Z2992⟩⟩,⟨⟨Z353,Z4225,Z353,Z353⟩,⟨Z1369,Z5060,Z1369,Z1369⟩,⟨(R (R u45 Z2312 45) u61 61),Z5988,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3299,(R Z6855 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R Z536 u43 43),Z4475,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5197 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2523 49),Z6180,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R (R Z7406 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3856,(R Z7831 u64 64),(R u1 Z41 1)⟩,⟨Z883,(R Z4809 u56 56),Z883,Z883⟩,⟨Z1824,(R (R Z5402 u20 20) u84 84),Z1824,Z1824⟩,⟨(R (R Z2812 u39 39) u56 56),Z6414,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z249,(R Z4107 u56 56),Z249,Z249⟩,⟨(R Z1199 u88 88),(R (R Z4947 u20 20) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z5603,Z2170,Z2170⟩,⟨(R u124 Z3034 124),(R (R Z6626 u64 64) u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4270 u20 20) u84 84),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1412,(R (R (R Z5084 u20 20) u56 56) u84 84),Z1412,Z1412⟩,⟨(R u109 Z2359 109),Z6024,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3351,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z559,Z4587,Z559,Z559⟩,⟨(R u29 Z1566 29),Z5225,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,(R (R Z7446 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u20 20),Z4838,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1846,Z5442,Z1846,Z1846⟩,⟨(R u103 Z2833 103),Z6496,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u102 Z288 102),Z4142,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1293 93),Z4974,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u107 Z2223 107),(R Z5668 u56 56),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u124 Z3091 124),Z6729,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z476,Z4327,Z476,Z476⟩,⟨(R u124 Z1458 124),Z5110,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6068,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨Z3427,(R (R Z7188 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z595,Z4734,Z595,Z595⟩,⟨(R (R Z1653 u80 80) u88 88),Z5261,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3692,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R Z7538 u64 64),(R u1 Z9 1)⟩,⟨(R Z694 u16 16),Z4767,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u102 Z1750 102),(R (R Z5328 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2662 124),(R (R Z6340 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z141,Z4022,Z141,Z141⟩,⟨(R u24 Z1099 24),Z4906,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z5516,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨Z2946,Z6558,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z333 103),Z4196,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1350,Z5014,Z1350,Z1350⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5849 u56 56),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z506,Z4422,Z506,Z506⟩,⟨(R u93 Z1497 93),(R Z5153 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R Z6140 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,(R (R Z7301 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z7770 u104 104),(R u65 Z27 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4788 u20 20) u84 84),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u107 Z1799 107),(R (R (R Z5359 u20 20) u56 56) u84 84),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2764,Z6380,Z2764,Z2764⟩⟩,⟨⟨(R Z190 u84 84),Z4065,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1151 24),Z4927,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R Z5547 u56 56),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨Z3017,(R Z6597 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u24 Z359 24),(R Z4239 u56 56),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1381,Z5066,Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z5996,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3314 u126 126),Z6863,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z543,Z4511,Z543,Z543⟩,⟨(R u93 Z1529 93),(R (R (R Z5204 u20 20) u56 56) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),Z6194,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3585,(R (R Z7416 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),Z4815,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1828,Z5420,Z1828,Z1828⟩,⟨Z2818,Z6422,Z2818,Z2818⟩⟩,⟨⟨Z268,Z4121,Z268,Z268⟩,⟨(R u24 Z1215 24),Z4953,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2177,(R Z5613 u56 56),Z2177,Z2177⟩,⟨Z3043,Z6640,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4286 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,Z5090,Z1419,Z1419⟩,⟨(R u45 Z2385 45),Z6034,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,(R Z7021 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z569,(R Z4658 u56 56),Z569,Z569⟩,⟨(R u93 Z1580 93),Z5236,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2574,Z6244,Z2574,Z2574⟩,⟨Z3641,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3980,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z981,Z4848,Z981,Z981⟩,⟨Z1853,Z5449,Z1853,Z1853⟩,⟨Z2871,Z6506,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z292 102),Z4148,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1309,Z4981,Z1309,Z1309⟩,⟨(R u107 Z2235 107),Z5701,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3096 124),(R Z6756 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z486,Z4366,Z486,Z486⟩,⟨(R u29 Z1473 29),Z5117,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6078,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3452,(R (R Z7193 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z606,Z4738,Z606,Z606⟩,⟨(R (R Z1657 u80 80) u88 88),Z5270,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3726,(R (R Z7471 u16 16) u80 80),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨(R Z719 u80 80),Z4771,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u102 Z1756 102),(R (R (R Z5336 u20 20) u56 56) u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2677 u84 84),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z163,(R Z4033 u56 56),Z163,Z163⟩,⟨(R u24 Z1111 24),Z4910,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2022 103),Z5522,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2965 62),(R Z6568 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z340,Z4202,Z340,Z340⟩,⟨Z1356,(R Z5038 u56 56),Z1356,Z1356⟩,⟨(R u124 Z2282 124),Z5962,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z3258 u111 111),(R Z6831 u104 104),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z510,Z4443,Z510,Z510⟩,⟨(R u29 Z1501 29),Z5177,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3524,(R Z7331 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3845,(R Z7790 u64 64),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4795 u20 20) u56 56) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1810 103),(R (R (R Z5369 u20 20) u56 56) u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u102 Z2776 102),Z6390,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z194,Z4071,Z194,Z194⟩,⟨(R u24 Z1158 24),Z4936,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2150,Z5571,Z2150,Z2150⟩,⟨(R (R Z3024 u43 43) u60 60),(R Z6608 u104 104),(R (R Z3024 u43 43) u60 60),(R (R Z3024 u43 43) u60 60)⟩⟩,⟨⟨Z366,(R (R Z4254 u20 20) u84 84),Z366,Z366⟩,⟨Z1400,(R (R Z5073 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u45 Z2330 45),Z6006,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3323,(R Z6882 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z548 107),(R Z4538 u56 56),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1552 u126 126),Z5211,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2531 49),(R Z6202 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3596,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z929,(R Z4822 u56 56),Z929,Z929⟩,⟨Z1832,(R Z5427 u56 56),Z1832,Z1832⟩,⟨Z2822,Z6432,Z2822,Z2822⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4128 u20 20) u84 84),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u29 Z1260 29),Z4959,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2183,Z5637,Z2183,Z2183⟩,⟨(R u124 Z3082 124),Z6656,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4296 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,Z5097,Z1440,Z1440⟩,⟨Z2440,Z6046,Z2440,Z2440⟩,⟨Z3382,(R (R Z7075 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z579,Z4671,Z579,Z579⟩,⟨(R u93 Z1590 93),(R Z5243 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z6262 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3647,(R (R Z7458 u16 16) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3988 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u84 84),(R Z4855 u56 56),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1860,Z5459,Z1860,Z1860⟩,⟨(R (R Z2889 u88 88) u104 104),Z6524,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z302,Z4163,Z302,Z302⟩,⟨Z1321,Z4990,Z1321,Z1321⟩,⟨(R (R u107 Z2240 107) u111 111),(R Z5713 u56 56),(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,⟨(R u124 Z3100 124),Z6770,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z492,Z4377,Z492,Z492⟩,⟨(R u93 Z1485 93),Z5126,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),Z6090,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3460,(R (R Z7197 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z614 u80 80),Z4746,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5294 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3735,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R Z7717 u64 64),(R u65 Z19 65)⟩,⟨Z724,Z4777,Z724,Z724⟩,⟨(R (R Z1786 u39 39) u43 43),(R (R Z5342 u20 20) u84 84),(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨(R u113 Z2708 113),Z6360,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4047,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1142 u88 88),(R Z4917 u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),Z5531,(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111)⟩,⟨Z2982,Z6576,Z2982,Z2982⟩⟩,⟨⟨(R u103 Z344 103),Z4211,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,(R Z5053 u56 56),Z1360,Z1360⟩,⟨(R u124 Z2287 124),Z5976,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3263 u111 111),(R Z6847 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z518,Z4466,Z518,Z518⟩,⟨(R u29 Z1505 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),Z6170,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,(R Z7382 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3852,(R (R Z7807 u64 64) u104 104),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4802,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,(R (R (R Z5378 u20 20) u56 56) u84 84),Z1820,Z1820⟩,⟨Z2802,(R Z6398 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z221 65),Z4079,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z4940 u20 20) u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2157,Z5593,Z2157,Z2157⟩,⟨(R u124 Z3030 124),(R Z6618 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4262 u20 20) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1408,(R (R Z5077 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z6016,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3328,(R (R Z6937 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z555,Z4563,Z555,Z555⟩,⟨(R u29 Z1556 29),(R Z5218 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z6216,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3617,(R (R Z7442 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,Z4831,Z934,Z934⟩,⟨Z1836,Z5433,Z1836,Z1836⟩,⟨(R u103 Z2829 103),Z6442,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z284,Z4136,Z284,Z284⟩,⟨(R u93 Z1281 93),Z4966,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,Z5653,Z2187,Z2187⟩,⟨(R u124 Z3086 124),Z6680,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z466,(R (R Z4312 u20 20) u84 84),Z466,Z466⟩,⟨(R u124 Z1449 124),Z5103,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6058,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3417,(R (R Z7151 u64 64) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z587 u16 16),Z4707,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1594 93),Z5251,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3661,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1065,(R Z4864 u56 56),Z1065,Z1065⟩,⟨(R Z1867 u104 104),(R Z5469 u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2893,(R Z6540 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z317,(R Z4175 u56 56),Z317,Z317⟩,⟨Z1328,Z4997,Z1328,Z1328⟩,⟨Z2255,Z5737,Z2255,Z2255⟩,⟨(R u124 Z3104 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z498,Z4393,Z498,Z498⟩,⟨(R u93 Z1489 93),Z5133,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2500 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3488,(R Z7240 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4752 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5314 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6322 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3758,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z7500 u64 64),(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4758,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1736,(R (R (R Z5323 u20 20) u56 56) u84 84),Z1736,Z1736⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6332 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R Z4900 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),(R Z5505 u56 56),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2933 113),Z6548,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4191 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1347,Z5007,Z1347,Z1347⟩,⟨(R u107 Z2272 107),(R Z5785 u56 56),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6787 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z503,Z4418,Z503,Z503⟩,⟨(R u93 Z1494 93),(R Z5144 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,(R (R Z7298 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3820,Z7748,(R u65 Z24 65)⟩,⟨Z767,(R (R Z4785 u20 20) u84 84),Z767,Z767⟩,⟨(R u107 (R u103 Z1796 103) 107),(R (R Z5353 u20 20) u84 84),(R u107 (R u103 Z1796 103) 107),(R u107 (R u103 Z1796 103) 107)⟩,⟨(R u62 Z2752 62),Z6374,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z185,(R (R Z4058 u20 20) u84 84),Z185,Z185⟩,⟨(R Z1147 u88 88),Z4924,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2115 109),Z5541,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),Z6588,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z354,Z4227,Z354,Z354⟩,⟨Z1370,Z5061,Z1370,Z1370⟩,⟨(R u109 Z2314 109),Z5990,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3307 124),(R Z6856 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z539,Z4487,Z539,Z539⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5198 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,(R (R Z7409 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R Z7832 u64 64),(R u1 Z42 1)⟩,⟨(R Z904 u20 20),Z4812,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1825,(R (R (R Z5408 u20 20) u56 56) u84 84),Z1825,Z1825⟩,⟨Z2815,Z6416,Z2815,Z2815⟩⟩,⟨⟨Z255,Z4117,Z255,Z255⟩,⟨(R u24 Z1203 24),(R (R (R Z4948 u20 20) u56 56) u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2171,(R Z5604 u56 56),Z2171,Z2171⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z6628 u64 64) u104 104),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4272 u20 20) u84 84),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1413,(R (R Z5087 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6026 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3352,(R Z6951 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z565,Z4588,Z565,Z565⟩,⟨(R u29 Z1567 29),Z5228,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,(R (R Z7447 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3927,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z962,Z4839,Z962,Z962⟩,⟨Z1847,Z5443,Z1847,Z1847⟩,⟨Z2835,Z6500,Z2835,Z2835⟩⟩,⟨⟨(R u102 Z289 102),Z4143,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1299 93),(R Z4975 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2224 107),Z5688,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u124 Z3092 124),(R Z6730 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z477,Z4328,Z477,Z477⟩,⟨(R Z1460 u84 84),(R Z5111 u56 56),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z6070 u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3430,(R (R Z7189 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R Z4735 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1654 u88 88),Z5263,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2603 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,(R (R Z7468 u16 16) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3769,Z7546,(R u1 Z10 1)⟩,⟨(R Z695 u16 16),(R (R Z4768 u20 20) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u102 Z1751 102),(R (R Z5329 u20 20) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u124 Z2665 124),(R (R Z6342 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z148,Z4023,Z148,Z148⟩,⟨Z1105,Z4907,Z1105,Z1105⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5517 u56 56),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u62 Z2952 62),Z6560,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z334,Z4198,Z334,Z334⟩,⟨Z1353,(R Z5017 u56 56),Z1353,Z1353⟩,⟨(R u107 Z2277 107),Z5954,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6805 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z507,Z4427,Z507,Z507⟩,⟨(R u93 Z1498 93),Z5156,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z6142,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R (R Z7305 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7775 u64 64) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4789 u20 20) u84 84),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u107 Z1800 107),(R (R Z5363 u20 20) u84 84),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨(R u102 Z2770 102),Z6384,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R Z191 u84 84),Z4066,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z1152 24),Z4930,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2128 109),Z5550,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3020 u43 43) u60 60),(R Z6602 u104 104),(R (R Z3020 u43 43) u60 60),(R (R Z3020 u43 43) u60 60)⟩⟩,⟨⟨Z360,Z4250,Z360,Z360⟩,⟨Z1383,Z5068,Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R Z5998 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,(R Z6868 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z544,Z4515,Z544,Z544⟩,⟨(R u93 Z1531 93),(R (R Z5207 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),Z6196,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,(R (R Z7421 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,Z4816,Z926,Z926⟩,⟨Z1829,Z5421,Z1829,Z1829⟩,⟨(R u103 Z2819 103),Z6424,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z270 u38 38),Z4123,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4954,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2179,Z5616,Z2179,Z2179⟩,⟨(R u107 Z3044 107),Z6644,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4288 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,Z5091,Z1425,Z1425⟩,⟨(R u45 Z2386 45),Z6036,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,(R (R Z7053 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z573,(R Z4659 u56 56),Z573,Z573⟩,⟨(R u93 Z1581 93),Z5237,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6254,Z2575,Z2575⟩,⟨Z3642,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3983,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z983 u84 84),Z4849,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1854,Z5453,Z1854,Z1854⟩,⟨Z2877,Z6508,Z2877,Z2877⟩⟩,⟨⟨(R u102 Z293 102),Z4151,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1310,Z4984,Z1310,Z1310⟩,⟨(R (R u107 Z2236 107) u111 111),(R Z5704 u56 56),(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,⟨(R u124 Z3097 124),(R Z6763 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z488,Z4367,Z488,Z488⟩,⟨(R u29 Z1475 29),Z5120,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2491 49),Z6080,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3454,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z611,Z4740,Z611,Z611⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5273 u56 56),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3729,(R (R Z7472 u16 16) u80 80),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R (R Z7611 u64 64) u104 104),(R u1 Z15 1)⟩,⟨(R Z720 u80 80),Z4772,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 Z1757 102),(R (R Z5339 u20 20) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2682 49),Z6350,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4034 u56 56),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,Z4911,Z1114,Z1114⟩,⟨(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),Z5525,(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111)⟩,⟨(R Z2970 u60 60),(R Z6570 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4203,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1357,Z5041,Z1357,Z1357⟩,⟨Z2283,(R (R Z5970 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3259,(R Z6840 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z511,Z4451,Z511,Z511⟩,⟨(R u29 Z1502 29),(R Z5183 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3525,(R Z7345 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R Z7795 u64 64),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4798 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1811 107),(R (R Z5372 u20 20) u84 84),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u102 Z2779 102),Z6392,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4073,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z4937 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2151,(R Z5583 u56 56),Z2151,Z2151⟩,⟨(R u124 Z3026 124),(R Z6612 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4256 u20 20) u84 84),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1403,(R (R Z5074 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6008,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3324,(R (R Z6886 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z550,(R Z4539 u56 56),Z550,Z550⟩,⟨Z1553,Z5212,Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R Z6204 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7437 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),Z4825,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1833,Z5430,Z1833,Z1833⟩,⟨(R u103 Z2823 103),Z6434,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z281,Z4132,Z281,Z281⟩,⟨(R u29 Z1266 29),Z4961,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2184,(R Z5643 u56 56),Z2184,Z2184⟩,⟨(R u124 Z3083 124),Z6658,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z455,(R (R (R Z4298 u20 20) u56 56) u84 84),Z455,Z455⟩,⟨Z1442,(R Z5098 u56 56),Z1442,Z1442⟩,⟨(R Z2456 u64 64),Z6048,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3384,(R (R Z7080 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z580,(R Z4694 u56 56),Z580,Z580⟩,⟨(R u93 Z1591 93),Z5246,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2579 49),(R Z6264 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,(R (R Z7459 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3989,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z4858,Z988,Z988⟩,⟨Z1864,(R Z5460 u56 56),Z1864,Z1864⟩,⟨(R (R Z2890 u88 88) u104 104),Z6534,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z305,Z4164,Z305,Z305⟩,⟨Z1322,Z4991,Z1322,Z1322⟩,⟨(R (R u107 Z2241 107) u111 111),Z5716,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u124 Z3101 124),(R Z6771 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z495,Z4379,Z495,Z495⟩,⟨(R u93 Z1486 93),Z5127,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z6094,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,(R (R Z7199 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z615,(R Z4747 u56 56),Z615,Z615⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5297,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3739,(R (R Z7481 u16 16) u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R Z7731 u64 64),(R u65 Z20 65)⟩,⟨(R Z745 u16 16),Z4779,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R Z5345 u20 20) u84 84),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u113 Z2720 113),Z6362,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z172,Z4048,Z172,Z172⟩,⟨(R Z1143 u88 88),Z4920,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),Z5532,(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,⟨(R u124 Z2986 124),Z6578,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4213,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1363,(R (R Z5057 u20 20) u84 84),Z1363,Z1363⟩,⟨(R u124 Z2288 124),Z5978,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u124 Z3295 124),(R Z6848 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z524,Z4467,Z524,Z524⟩,⟨(R u29 Z1506 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3555,(R (R Z7400 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3853,(R (R Z7814 u64 64) u104 104),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4803,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,(R (R Z5381 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2805,(R Z6400 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z232 65),Z4083,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R (R Z4941 u20 20) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2158,(R Z5594 u56 56),Z2158,Z2158⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z6620 u104 104),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4263 u20 20) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1409,(R (R Z5078 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6018,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3331,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u107 Z556 107),Z4572,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1557 29),Z5221,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2552 113),Z6224,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3618,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,Z4833,Z936,Z936⟩,⟨Z1837,Z5436,Z1837,Z1837⟩,⟨(R u103 Z2830 103),(R Z6445 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z285,Z4137,Z285,Z285⟩,⟨(R u93 Z1286 93),Z4968,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,Z5656,Z2188,Z2188⟩,⟨(R u124 Z3087 124),Z6696,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z471,Z4314,Z471,Z471⟩,⟨Z1451,Z5104,Z1451,Z1451⟩,⟨(R (R Z2460 u16 16) u64 64),Z6060,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3418,(R Z7157 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R Z591 u16 16),(R Z4719 u56 56),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5254 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3689,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z4867,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u104 104),Z5472,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2895 49),Z6541,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z321,(R Z4176 u56 56),Z321,Z321⟩,⟨Z1330,(R Z4998 u56 56),Z1330,Z1330⟩,⟨Z2260,Z5746,Z2260,Z2260⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z499,Z4402,Z499,Z499⟩,⟨(R u93 Z1490 93),Z5137,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2502 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3489,(R Z7264 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4753,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,(R (R Z5316 u20 20) u84 84),Z1712,Z1712⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6324 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3759,(R (R Z7486 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,Z7532,(R u1 Z7 1)⟩,⟨Z671,Z4761,Z671,Z671⟩,⟨(R Z1737 u38 38),(R (R Z5326 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u124 Z2659 124),(R (R Z6334 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z129 65),Z4007,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z4904,Z1095,Z1095⟩,⟨(R u102 Z1970 102),Z5510,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2939 113),Z6552,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z331,(R (R Z4192 u20 20) u84 84),Z331,Z331⟩,⟨Z1348,(R Z5008 u56 56),Z1348,Z1348⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5843 u56 56),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6789 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z504,Z4419,Z504,Z504⟩,⟨(R u93 Z1495 93),Z5147,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,(R Z7753 u64 64),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R (R Z4786 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1797 103),(R (R Z5356 u20 20) u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6376,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z188 u84 84),Z4062,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1148,Z4925,Z1148,Z1148⟩,⟨(R u109 Z2116 109),Z5544,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z6592,Z2999,Z2999⟩⟩,⟨⟨(R u24 Z356 24),(R Z4237 u56 56),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1376,Z5062,Z1376,Z1376⟩,⟨(R u109 Z2316 109),Z5992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3308 124),(R Z6857 u104 104),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z541,(R Z4498 u56 56),Z541,Z541⟩,⟨(R u93 Z1527 93),(R (R Z5201 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),Z6190,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3581,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z905 u20 20),Z4813,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1826,(R (R Z5411 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u103 Z2816 103),(R Z6418 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z258,Z4118,Z258,Z258⟩,⟨(R u24 Z1204 24),(R (R Z4951 u20 20) u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2173,Z5607,Z2173,Z2173⟩,⟨Z3038,Z6636,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4274 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5088,Z1414,Z1414⟩,⟨(R u109 Z2362 109),(R Z6028 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3353,(R Z7008 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z567,Z4655,Z567,Z567⟩,⟨(R u29 Z1568 29),(R Z5231 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,(R (R Z7450 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3975,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z4842,Z979,Z979⟩,⟨Z1848,Z5444,Z1848,Z1848⟩,⟨Z2867,(R Z6502 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z290,Z4144,Z290,Z290⟩,⟨Z1304,Z4978,Z1304,Z1304⟩,⟨(R u107 Z2229 107),(R Z5689 u56 56),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3093 124),(R (R Z6733 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z478,Z4341,Z478,Z478⟩,⟨(R u29 Z1468 29),Z5114,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6072 u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3434,(R (R Z7191 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z600,Z4736,Z600,Z600⟩,⟨(R Z1655 u80 80),(R Z5264 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,(R (R Z7469 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3771,(R Z7551 u64 64),(R u1 Z11 1)⟩,⟨Z714,Z4769,Z714,Z714⟩,⟨Z1754,(R (R Z5330 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u124 Z2668 124),(R (R Z6344 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z159,Z4030,Z159,Z159⟩,⟨(R u24 Z1107 24),Z4908,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z5520,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u62 Z2963 62),Z6562,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u103 Z335 103),Z4199,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1354,Z5020,Z1354,Z1354⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5956,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6809,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z508,Z4430,Z508,Z508⟩,⟨(R u93 Z1499 93),Z5173,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z6146,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,Z7776,(R u65 Z29 65)⟩,⟨(R Z776 u111 111),(R (R Z4792 u20 20) u84 84),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u107 (R u103 Z1808 103) 107),(R (R Z5366 u20 20) u84 84),(R u107 (R u103 Z1808 103) 107),(R u107 (R u103 Z1808 103) 107)⟩,⟨(R u102 Z2772 102),Z6386,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R Z192 u84 84),Z4067,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1154 24),Z4932,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2136,Z5567,Z2136,Z2136⟩,⟨(R (R Z3022 u43 43) u60 60),(R Z6604 u104 104),(R (R Z3022 u43 43) u60 60),(R (R Z3022 u43 43) u60 60)⟩⟩,⟨⟨(R u24 Z363 24),Z4251,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1394,(R Z5069 u56 56),Z1394,Z1394⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u111 111),(R Z6000 u104 104),(R (R u109 (R Z2328 u101 101) 109) u111 111),(R (R u109 (R Z2328 u101 101) 109) u111 111)⟩,⟨Z3318,(R Z6877 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z545 107),Z4525,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1532 93),Z5208,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),Z6198,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z927,Z4819,Z927,Z927⟩,⟨Z1830,Z5424,Z1830,Z1830⟩,⟨Z2820,Z6426,Z2820,Z2820⟩⟩,⟨⟨Z275,Z4124,Z275,Z275⟩,⟨Z1254,Z4955,Z1254,Z1254⟩,⟨Z2180,Z5633,Z2180,Z2180⟩,⟨(R u124 Z3079 124),Z6648,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4294 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5092,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2398 45),Z6038,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3373,(R (R Z7071 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z574,(R Z4660 u56 56),Z574,Z574⟩,⟨(R u93 Z1582 93),Z5240,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6256,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,(R (R Z7454 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3986 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z984 u84 84),Z4852,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1858,Z5454,Z1858,Z1858⟩,⟨(R Z2887 u104 104),Z6516,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z294,Z4152,Z294,Z294⟩,⟨Z1311,Z4986,Z1311,Z1311⟩,⟨(R (R u107 Z2237 107) u111 111),Z5710,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,⟨(R u124 Z3098 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z489,Z4368,Z489,Z489⟩,⟨(R (R u29 Z1483 29) u61 61),Z5122,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2492 49),Z6086,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,(R (R Z7195 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z612 u80 80),Z4741,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5276,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3730,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3795,(R Z7617 u64 64),(R u1 Z16 1)⟩,⟨(R Z721 u80 80),Z4773,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1762,(R (R Z5340 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2687 49),Z6352,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4035 u56 56),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1127,Z4914,Z1127,Z1127⟩,⟨(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),Z5527,(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111)⟩,⟨(R u124 Z2975 124),(R Z6572 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4206,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,(R Z5047 u56 56),Z1358,Z1358⟩,⟨(R u124 Z2284 124),(R (R Z5972 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3260 u111 111),Z6841,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z512,(R Z4454 u56 56),Z512,Z512⟩,⟨(R u29 Z1503 29),Z5186,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),Z6162,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3545,(R Z7369 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3848,(R Z7797 u104 104),Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4800,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,(R (R Z5375 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2782 u126 126),Z6396,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4074,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1193,(R (R Z4938 u20 20) u84 84),Z1193,Z1193⟩,⟨Z2152,Z5588,Z2152,Z2152⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z6614 u104 104),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4258 u20 20) u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1406,(R (R Z5075 u20 20) u84 84),Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z6012,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3325,(R (R Z6902 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u107 Z551 107),Z4551,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1554 29),Z5215,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),Z6206,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,(R (R Z7438 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z932 u84 84),Z4827,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1834,Z5431,Z1834,Z1834⟩,⟨(R u103 Z2827 103),Z6436,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u102 Z282 102),Z4134,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1267 29),(R Z4962 u56 56),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2185,Z5646,Z2185,Z2185⟩,⟨(R u124 Z3084 124),Z6660,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z459,(R (R Z4310 u20 20) u84 84),Z459,Z459⟩,⟨(R u124 Z1443 124),Z5101,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2457 u16 16),Z6050,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3385,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z581,(R Z4695 u56 56),Z581,Z581⟩,⟨(R u93 Z1592 93),Z5247,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),Z6278,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3651,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z4861,Z1042,Z1042⟩,⟨(R Z1865 u104 104),Z5463,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6536,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z308,Z4171,Z308,Z308⟩,⟨Z1323,Z4992,Z1323,Z1323⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨(R u124 Z3102 124),(R Z6778 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z496,Z4380,Z496,Z496⟩,⟨(R u93 Z1487 93),Z5128,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),Z6096,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,(R (R Z7200 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z616 u80 80),Z4750,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5309 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2626,Z2626⟩,⟨Z3741,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7741 u104 104),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),(R Z4780 u56 56),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z5347 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2731 u101 101),Z6364,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z176,Z4051,Z176,Z176⟩,⟨(R Z1144 u88 88),(R (R Z4921 u20 20) u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,Z5535,Z2048,Z2048⟩,⟨(R u124 Z2987 124),Z6580,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4215,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1364,Z5058,Z1364,Z1364⟩,⟨(R u45 Z2297 45),Z5980,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3296 124),Z6849,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z529,Z4469,Z529,Z529⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5195 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2521 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3559,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R (R Z7816 u64 64) u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4806,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R (R Z5398 u20 20) u84 84),Z1822,Z1822⟩,⟨(R (R Z2810 u39 39) u56 56),Z6408,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z244 u101 101),Z4095,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1197 u88 88),(R (R Z4942 u20 20) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2159,Z5598,Z2159,Z2159⟩,⟨(R u124 Z3032 124),(R Z6622 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4266 u20 20) u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1410,(R (R Z5081 u20 20) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2356 109),Z6020,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3337,(R (R Z6939 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u107 Z557 107),(R Z4575 u56 56),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1564 29),Z5223,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),Z6228,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,(R (R Z7444 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z957 u20 20),(R Z4834 u56 56),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1838,Z5438,Z1838,Z1838⟩,⟨Z2831,(R Z6446 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u102 Z286 102),Z4139,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1287 93),Z4969,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2217 107),Z5662,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u124 Z3089 124),Z6704,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z472,Z4316,Z472,Z472⟩,⟨(R u124 Z1452 124),Z5105,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6062,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3422,(R (R Z7173 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z593,(R Z4720 u56 56),Z593,Z593⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3690,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3996,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4884,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u104 104),Z5489,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2902 49),Z6542,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4187,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1335,Z5001,Z1335,Z1335⟩,⟨(R (R Z2266 u43 43) u60 60),(R Z5749 u56 56),(R (R Z2266 u43 43) u60 60),(R (R Z2266 u43 43) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6784 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z500,(R Z4405 u56 56),Z500,Z500⟩,⟨(R u93 Z1491 93),Z5138,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2504 49),Z6114,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3491,(R Z7277 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4755,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1733 u38 38),(R (R Z5317 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6326 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3760,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34150 ok34150)
