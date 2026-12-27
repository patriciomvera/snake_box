import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s37196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 972859992011096072) (lf 57349)) (node (lf 1417261) (lf 1144014371850010678) (lf 1071946878650023972) (lf 1417261)) (node (lf 57729796874249) (lf 810743596075876398) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 9372063005305799114848) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13356032135) (lf 3424599) (lf 738667307924226060) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 123156241842260) (lf 135252279214128) (lf 92487031301390908245950482)) (node (lf 1513262256791060552) (lf 8264961099116549947444) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129454063665) (lf 85221681496078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12080816274) (lf 109964249595939) (lf 675621313334919188) (lf 12080816274)) (node (lf 106115288719529) (lf 8855220874082240544808) (lf 1044942872938086468) (lf 106115288719529)) (node (lf 1810587) (lf 9298077847537477845046) (lf 1810587) (lf 1810587)) (node (lf 140204444672215) (lf 91269867634726) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413499013) (lf 864786796906020910) (lf 7231862349700968775702) (lf 99517413499013)) (node (lf 1040447) (lf 6715425585324827770924) (lf 1040447) (lf 1040447)) (node (lf 1990891) (lf 963880277192114248) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678910) (lf 138001997725766) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597575) (lf 3522869) (lf 891787497708060680) (lf 1597575)) (node (lf 103365704237220) (lf 1080969474624847936) (lf 9076680879959936892964) (lf 103365704237220)) (node (lf 1044945627757707400) (lf 7379562416274619760686) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1130512367248523272) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 8560181039900245147660) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 1008923977362178134) (lf 655408) (lf 101716973740197)) (node (lf 12544308438262509879364) (lf 9150485879449511854132) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 118757658886164) (lf 16577880243) (lf 16577880243))) (node (node (lf 117659959222418) (lf 963862690173468712) (lf 747678907372978196) (lf 117659959222418)) (node (lf 516147) (lf 7896071247040891846696) (lf 135253218738246) (lf 516147)) (node (lf 6241820749) (lf 9371954895824997842998) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957162926262) (lf 138001997414448) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811120682653817520134) (lf 1080971124630487086) (lf 101165136478230) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 9150404810258172526636) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 9372081006510169096264) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 138005219033168) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 107761266884616) (lf 4630683653)) (node (lf 91277957880799342247591950) (lf 963880277192015907) (lf 127554355527716) (lf 91277957880799342247591950)) (node (lf 59928820162573) (lf 9371846805035894243374) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856897071) (lf 698139315498287116) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3154239495) (lf 3244399) (lf 6125057700878335901710) (lf 3154239495)) (node (lf 1499191) (lf 1117015865977405536) (lf 1044942878038360132) (lf 1499191)) (node (lf 119311441649815) (lf 8855401024664405458996) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434528969722038816768052) (lf 1130512368188047382) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1279072875734794252) (lf 819749701120606252) (lf 101165002752020) (lf 1279072875734794252)) (node (lf 2056371) (lf 9150503887250951602216) (lf 127557845221480) (lf 2056371)) (node (lf 15101321431) (lf 8265060184905422045248) (lf 15101321431) (lf 15101321431)) (node (lf 136905641238713) (lf 12349300816) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727649128487) (lf 918841538447507508) (lf 107762206408726) (lf 57727649128487)) (node (lf 97926090784102505085681668) (lf 8855337969871575646252) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 9298239989218691383372) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 1130537662458789992) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3539273) (lf 127552476479496) (lf 4764803079)) (node (lf 35737416622121) (lf 963882483530252364) (lf 108862791794726) (lf 35737416622121)) (node (lf 16040681671) (lf 9150548926545760272430) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 1044920335097200652) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3219847) (lf 882783597659455502) (lf 10134659219)) (node (lf 100617327796375) (lf 1144052852273938499) (lf 130854232637548) (lf 100617327796375)) (node (lf 136354006221000) (lf 8265006136212335362102) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440377399) (lf 1130511269615927332) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1466531) (lf 1008913530458210348) (lf 1098959680724140052) (lf 1466531)) (node (lf 12953559221) (lf 9150666016837537234984) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 8855446067257749012544) (lf 843877) (lf 843877)) (node (lf 2072701) (lf 1044942876092203076) (lf 2072701) (lf 2072701))) (node (node (lf 128105521160329) (lf 864791194952532022) (lf 135249997512726) (lf 128105521160329)) (node (lf 14430052551) (lf 9150548925446248644652) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 1144050653250650196) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 16846340214) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3408175) (lf 972867688592605192) (lf 90119)) (node (lf 26941055082509) (lf 900825483422752832) (lf 891813892295540772) (lf 26941055082509)) (node (lf 119310502125765) (lf 9297969756748374245422) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803241) (lf 698134917183275016) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 4899020805) (lf 3440987) (lf 972867688861040652) (lf 4899020805)) (node (lf 12282388627) (lf 131954482479188) (lf 118760409694256) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 7379562419573154644020) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175186152) (lf 16845488142) (lf 16175186152) (lf 16175186152))) (node (node (lf 1237015) (lf 783718705078321192) (lf 6125057704176870785044) (lf 1237015)) (node (lf 136902151184565) (lf 9150395800859894513704) (lf 135253084520516) (lf 136902151184565)) (node (lf 1826971) (lf 1080963973643927606) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 91269867864102) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412490009117514285188) (lf 900815587818102830) (lf 738672809508896790) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 810742496564248620) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1135017065582329928) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 13288824902) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3473719) (lf 1098953083654111240) (lf 1335443)) (node (lf 103365704188044) (lf 1135012670153392192) (lf 9002902910864219226148) (lf 103365704188044)) (node (lf 7181279307) (lf 8265006131814288850990) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 138003205914632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167489029) (lf 3342691) (lf 1071933684510752780) (lf 5167489029)) (node (lf 103916265447573) (lf 1117010363385823299) (lf 1769520) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 7896125296833490157620) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867123) (lf 85222084149268) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 153933104447496) (lf 1008913530189774888) (lf 882786895388868628) (lf 153933104447496)) (node (lf 11585104751533025017898) (lf 9298023796645367906344) (lf 134154915053648) (lf 11585104751533025017898)) (node (lf 761933) (lf 9372062982216054931510) (lf 761933) (lf 761933)) (node (lf 1693419988264583272) (lf 127553751547952) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100617059360903) (lf 1135014320159031342) (lf 1107967979624464406) (lf 100617059360903)) (node (lf 614467) (lf 7527136367765052981292) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 1117004865827668044) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 138004280311912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 108860778528776) (lf 11074084997)) (node (lf 131403384971431) (lf 1008916280780783688) (lf 118758396264486) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 8855355985369596788782) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666995246) (lf 747682759690207244) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171591) (lf 3457393) (lf 7305649321597894688782) (lf 1171591)) (node (lf 11437260579116744491030) (lf 1135030264486920288) (lf 108863999836230) (lf 11437260579116744491030)) (node (lf 9076798002144061571270) (lf 8855446060660679245876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028069) (lf 138003206029334) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 157236471513102) (lf 900814494413422636) (lf 882786896194338836) (lf 157236471513102)) (node (lf 9224227824150015983770) (lf 1080956277062533160) (lf 16376332404) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 9371864829330008408128) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521933496) (lf 12349300844) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57727112224777) (lf 107214463991860) (lf 1071939182068891670) (lf 57727112224777)) (node (lf 125907840344261) (lf 918828887621337132) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 1008923970718318676) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 130852286480492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617434119) (lf 3211601) (lf 135249057988616) (lf 2617434119)) (node (lf 62125695672361) (lf 1117004865827602467) (lf 1071947978161913894) (lf 62125695672361)) (node (lf 16040648847) (lf 9150593962542034059310) (lf 16040648847) (lf 16040648847)) (node (lf 17114718383) (lf 1130534357749841932) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 78072573984782) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 7379472340983537303592) (lf 891820485607211076) (lf 135802505322663)) (node (lf 761939) (lf 7527172402059630149686) (lf 761939) (lf 761939)) (node (lf 66528440279095) (lf 90170356236324) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 55528357437477) (lf 1116987273641295907) (lf 118757188796436) (lf 55528357437477)) (node (lf 16980091061) (lf 9372062974519473537064) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 9298239982621621616704) (lf 843843) (lf 843843)) (node (lf 114852565098911132447113276) (lf 1071964473856475204) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1044936279962468488) (lf 918834390481076278) (lf 7305658340891777351716) (lf 1044936279962468488)) (node (lf 14430036103) (lf 9150593961442522431532) (lf 14430036103) (lf 14430036103)) (node (lf 108807456308923179341512744) (lf 9298167937122211463254) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 5534689829625983565832) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 828753600028393480) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 105564055699520) (lf 1098979475154960420) (lf 90671650296583557193433100)) (node (lf 119310502125705) (lf 7527091332868290822190) (lf 119310502125705) (lf 119310502125705)) (node (lf 9150666052579048063144) (lf 1130493675550572552) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13490004103) (lf 3318163) (lf 101164465389580) (lf 13490004103)) (node (lf 1482805) (lf 138549404860500) (lf 108857020432432) (lf 1482805)) (node (lf 5839151123) (lf 8855301945472603127860) (lf 5839151123) (lf 5839151123)) (node (lf 16175186152) (lf 1130494775867523092) (lf 16175186152) (lf 16175186152))) (node (node (lf 450583) (lf 864783498371137576) (lf 7305649324896429572116) (lf 450583)) (node (lf 1116998273120780468) (lf 819747496795750440) (lf 1098987168514834502) (lf 1116998273120780468)) (node (lf 2056395) (lf 8265105215404137693238) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 1098969578946330662) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30239724216359) (lf 918841538044854318) (lf 90170020102166) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 9297969755648862617644) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 8855446071655795523656) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 16846094416) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3440955) (lf 118759604944904) (lf 872488965)) (node (lf 26941189316623) (lf 1144019866924638272) (lf 1044953871812460580) (lf 26941189316623)) (node (lf 1663115) (lf 9371810776238875213870) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 137997836976136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472331) (lf 3309929) (lf 14496661516) (lf 13758472331)) (node (lf 134702591025301) (lf 1144031964036055126) (lf 15570108464) (lf 134702591025301)) (node (lf 12617996332616565440534) (lf 9371864822732938641460) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867109) (lf 1130538756333289492) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 18790662152) (lf 1144006675268616232) (lf 1071938082557001748) (lf 18790662152)) (node (lf 1548443) (lf 8855337967672552390696) (lf 1071984262045827152) (lf 1548443)) (node (lf 16980353229) (lf 7896107289032050409536) (lf 16980353229) (lf 16980353229)) (node (lf 206716307144808) (lf 138004682096688) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8486285992611741450374) (lf 819754099167117364) (lf 118759605059606) (lf 8486285992611741450374)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 9150548943038434689100) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 138004682965102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 1098953083654373384) (lf 13221601413)) (node (lf 1071961176664260774) (lf 1135017070347386952) (lf 882806693175001126) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 963865983540953134) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 101165472776204) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171593) (lf 3252619) (lf 8781388847497343172622) (lf 1171593)) (node (lf 11437512784544503480342) (lf 1144037463741677664) (lf 12348915792) (lf 11437512784544503480342)) (node (lf 9076798002144061472918) (lf 9150666023434607001652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982863588) (lf 1130538756467507222) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1335331) (lf 918828887084392492) (lf 9002893894868871446548) (lf 1335331)) (node (lf 532541) (lf 8265105207707556298792) (lf 16509747308) (lf 532541)) (node (lf 1585320401457348688) (lf 1116998268757901376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056315) (lf 138005219573878) (lf 2056315) (lf 2056315))) (node (node (lf 92919941079177) (lf 1008905283517022260) (lf 1071975468637208598) (lf 92919941079177)) (node (lf 1026930679425286276) (lf 9371864818334892130348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1144031961552699476) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 1269868) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3277139) (lf 666609713886167052) (lf 10134560903)) (node (lf 11216124835161333678120) (lf 1135019264605519939) (lf 127554489745446) (lf 11216124835161333678120)) (node (lf 130856783528078) (lf 9298239972726016966702) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856946257) (lf 137998239137806) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 172037) (lf 3359103) (lf 14496677902) (lf 172037)) (node (lf 9076653869361651925158) (lf 9150359772062875484200) (lf 1044942872669454404) (lf 9076653869361651925158)) (node (lf 1007711) (lf 8855337975369133785142) (lf 1007711) (lf 1007711)) (node (lf 69826975162455) (lf 91269867372582) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88255274414891845003001860) (lf 1135014320024813612) (lf 1044916484659019796) (lf 88255274414891845003001860)) (node (lf 4362592303) (lf 7379481350381815316524) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 9372081002112122585152) (lf 1925349) (lf 1925349)) (node (lf 1139548161054572732) (lf 13154607172) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7181033515) (lf 963877534855512118) (lf 9002758795676143108132) (lf 7181033515)) (node (lf 57729259987013) (lf 9298239971626505338924) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 9372026971011221946454) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 7231790284410349322248) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 9002758780282980319240) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 963875879145463872) (lf 8560172045895129923620) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 8855256906177794457646) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052578913616040) (lf 137997836484616) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812293645844612) (lf 3473761) (lf 101164465881100) (lf 900812293645844612)) (node (lf 11363464594523139899412) (lf 139648916504660) (lf 127550328799280) (lf 11363464594523139899412)) (node (lf 16309182611) (lf 7527172400960118521908) (lf 16309182611) (lf 16309182611)) (node (lf 7986896947) (lf 1130511268542185492) (lf 7986896947) (lf 7986896947))) (node (node (lf 118209782145171) (lf 918826688060915747) (lf 90169885884436) (lf 118209782145171)) (node (lf 516157) (lf 9297978760649094119464) (lf 14497136710) (lf 516157)) (node (lf 6510321749) (lf 9371909859828724056118) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363734) (lf 16845832240) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 56628540203047) (lf 1008901984982138926) (lf 972868789043773462) (lf 56628540203047)) (node (lf 175926223028272) (lf 819749695819005996) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 9298239987019668127816) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 16845209680) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 882780299124572168) (lf 1409392645)) (node (lf 61026049810447) (lf 109956800512035) (lf 1108004266595762212) (lf 61026049810447)) (node (lf 42336231399437) (lf 8265042160611307880494) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1130538755527983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 3195245) (lf 6051198666989325418510) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 1080987063388209219) (lf 16509747248) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1116991671688134708) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305913909) (lf 1130494776001740822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 156134677839884) (lf 878297596391964716) (lf 891813891221798932) (lf 156134677839884)) (node (lf 1564827) (lf 918826688598081576) (lf 884816) (lf 1564827)) (node (lf 794719) (lf 9298059838636526469184) (lf 794719) (lf 794719)) (node (lf 136905775456473) (lf 2056240) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 26940786663461) (lf 900827139937992756) (lf 12349259798) (lf 26940786663461)) (node (lf 42336097181701) (lf 7527172396562072010796) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986864231) (lf 9150593979034708475980) (lf 7986864231) (lf 7986864231)) (node (lf 3211535) (lf 127553751580776) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1071975467697684488) (lf 1105927)) (node (lf 8781505959233624260750) (lf 112161125466188) (lf 101166210711590) (lf 8781505959233624260750)) (node (lf 112713499443340) (lf 1135002771931168814) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203907735727) (lf 1130512367516958732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 3424633) (lf 747675608838094862) (lf 1543675923)) (node (lf 105015777091735) (lf 1144046259834699888) (lf 1769656) (lf 105015777091735)) (node (lf 136903762043081) (lf 9372080995515052818484) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135041812513980596) (lf 90170355744804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 963864889196724268) (lf 108861583835156) (lf 417827)) (node (lf 8389107765) (lf 8855446054063609479208) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802128) (lf 8855401031261475225664) (lf 193520556802128) (lf 193520556802128)) (node (lf 2072827) (lf 107762542051396) (lf 2072827) (lf 2072827))) (node (node (lf 128104447402121) (lf 1135006073083625524) (lf 127553416003606) (lf 128104447402121)) (node (lf 12027664485213765386246) (lf 1135001672419541036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870068535266164902) (lf 1144037459110920276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 16846274670) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 6051207673089068548108) (lf 11208351879)) (node (lf 3557187603) (lf 1144026468625399884) (lf 12348686384) (lf 3557187603)) (node (lf 62127843418185) (lf 9372080992216517935150) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 1130512367651176462) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3556941829) (lf 3473791) (lf 6051207677487115059220) (lf 3556941829)) (node (lf 9076653868811560468630) (lf 7084333443002902364200) (lf 1044953873959944260) (lf 9076653868811560468630)) (node (lf 1827037) (lf 7896125297933001785398) (lf 1827037) (lf 1827037)) (node (lf 140204444672243) (lf 138001058676774) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125905692598437) (lf 810743601377476654) (lf 134150351650836) (lf 125905692598437)) (node (lf 516151) (lf 8855220876281263800364) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8855355999663247949896) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 138001997496390) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15772000427) (lf 1008913531129298998) (lf 882795691481890852) (lf 15772000427)) (node (lf 57729259986953) (lf 6715425586424339398702) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 9150666047623862812768) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326247) (lf 8559955857719852957704) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 82472499068936) (lf 90117)) (node (lf 26941055131685) (lf 1144021519950659638) (lf 1098968476816900132) (lf 26941055131685)) (node (lf 12101424440460528091144) (lf 7896017207143898185774) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835899561) (lf 9372081019704308629600) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1122313) (lf 3539287) (lf 828752500785184780) (lf 1122313)) (node (lf 12282405043) (lf 123151745450051) (lf 1507376) (lf 12282405043)) (node (lf 1513271052884082760) (lf 9150404814656219037748) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312605488510992464) (lf 137998239629326) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98966046916740) (lf 136350381572163) (lf 972859992816402452) (lf 98966046916740)) (node (lf 136902151184567) (lf 9297942731852075089960) (lf 127556503011396) (lf 136902151184567)) (node (lf 1827027) (lf 9371864823832450269238) (lf 1827027) (lf 1827027)) (node (lf 140204444672183) (lf 137999850012710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229502117) (lf 878307492130979886) (lf 7305649325995941199894) (lf 125906229502117)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1008916274136907848) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 1130534361642156102) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1204363) (lf 3359031) (lf 74772159791112) (lf 1204363)) (node (lf 95119165653132) (lf 1116998268757737507) (lf 107763145932836) (lf 95119165653132)) (node (lf 1044953874296258696) (lf 7527136368864564609070) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1126030764498567338) (lf 85221278613512) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1155085) (lf 3195235) (lf 108861046964236) (lf 1155085)) (node (lf 134702591025331) (lf 1080981569252753494) (lf 127557845188656) (lf 134702591025331)) (node (lf 12544200348022960848916) (lf 9298059832039456702516) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16309182643) (lf 118757188919316) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 1008898681950502947) (lf 8560036929110215540756) (lf 963870385950048390)) (node (lf 516139) (lf 8265006128515753967656) (lf 127557845188688) (lf 516139)) (node (lf 8389369941) (lf 9150666024534118629430) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 10402529328) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120685952352403462) (lf 1116988376039227438) (lf 118757322522646) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 9297978762848117375020) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 963882476215369804) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 1269840) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 891787498379329544) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 963880282359513160) (lf 11006738468) (lf 91277957943850287122169870)) (node (lf 59929625468997) (lf 918829987132964910) (lf 59929625468997) (lf 59929625468997)) (node (lf 69826572574767) (lf 666609718919331852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1215997189164187654) (lf 3285391) (lf 738668407435853838) (lf 1215997189164187654)) (node (lf 65424633258023) (lf 1135030259721961507) (lf 107764488437828) (lf 65424633258023)) (node (lf 135804250415255) (lf 9150548929844295155764) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028083) (lf 85222218137622) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 157234323701774) (lf 864785697394393132) (lf 1098979474081218580) (lf 157234323701774)) (node (lf 1400987) (lf 9298077839840896450600) (lf 1071984269159415912) (lf 1400987)) (node (lf 1843423) (lf 8855355995265201438784) (lf 1843423) (lf 1843423)) (node (lf 136905641107641) (lf 16845832272) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57727112241161) (lf 98961684070435) (lf 108861718052886) (lf 57727112241161)) (node (lf 97926681079912863791333380) (lf 9150485875051465343020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9372026965513663807564) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 1130538761970434152) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 9127690248) (lf 1543626759)) (node (lf 62125695688745) (lf 1008918477656555596) (lf 118758396526630) (lf 62125695688745)) (node (lf 13624729743) (lf 9298122879135705120814) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 1130531059214909452) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 3375485) (lf 107761669537806) (lf 14161191059)) (node (lf 135801968418983) (lf 1144052856904466556) (lf 1507436) (lf 135801968418983)) (node (lf 1117015867454570696) (lf 8855301946572114755638) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511271) (lf 891802896575283236) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1351717) (lf 1080958479508570156) (lf 1107966880113098772) (lf 1351717)) (node (lf 12953559213) (lf 9298239969427482083368) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 9150593972437638709312) (lf 876645) (lf 876645)) (node (lf 14020088513050675347516) (lf 1130531062973005892) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 828755251310133384) (lf 900819991971561526) (lf 747687701318516772) (lf 828755251310133384)) (node (lf 15503794375) (lf 9298122878036193493036) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 1144052852273938516) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522847) (lf 630578717843881992) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548871) (lf 3457327) (lf 9002749773083725561864) (lf 548871)) (node (lf 59926672416805) (lf 900827140743299136) (lf 118759605174308) (lf 59926672416805)) (node (lf 128106595147973) (lf 9371756733043346669614) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 1130480481410842632) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 4899282953) (lf 3473755) (lf 8560027917512914272268) (lf 4899282953)) (node (lf 16308953267) (lf 136350381572180) (lf 1044942872669356080) (lf 16308953267)) (node (lf 1728595) (lf 864790090139303988) (lf 1728595) (lf 1728595)) (node (lf 16175186152) (lf 675621316220600340) (lf 16175186152) (lf 16175186152))) (node (node (lf 188435) (lf 878297596123529256) (lf 738671705970737172) (lf 188435)) (node (lf 136901614280873) (lf 9297969753449839362088) (lf 118760544010310) (lf 136901614280873)) (node (lf 1728715) (lf 1116992771199762486) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 137999850242086) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526037914533249156) (lf 900827139535339566) (lf 8781388851895389683734) (lf 8412526037914533249156)) (node (lf 17114325175) (lf 7896017206044386557996) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1144024264971288648) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 13288562758) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3506487) (lf 9127198728) (lf 1597587)) (node (lf 1433647) (lf 1135012667535679552) (lf 9076689887159191650340) (lf 1433647)) (node (lf 1679563) (lf 8855301942174068244526) (lf 1679563) (lf 1679563)) (node (lf 68726792478765) (lf 1044920334828765192) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5167751181) (lf 3178857) (lf 9395896332) (lf 5167751181)) (node (lf 134702859493557) (lf 1117010368419266646) (lf 127550597431344) (lf 134702859493557)) (node (lf 12544308438262509764628) (lf 8265060178308352278580) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306159701) (lf 1071941933398343700) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 153933104447496) (lf 1080956280485314600) (lf 81369229557780) (lf 153933104447496)) (node (lf 1564861) (lf 7527172394363048755240) (lf 135254426697808) (lf 1564861)) (node (lf 1024093) (lf 9372080996614564446262) (lf 1024093) (lf 1024093)) (node (lf 206716307161204) (lf 138004279394352) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 127005875364007) (lf 1144009971319816227) (lf 10066722838) (lf 127005875364007)) (node (lf 680003) (lf 864785692092792876) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1135019264605585484) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 14496784492) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 118756383260680) (lf 13221568645)) (node (lf 131404458746023) (lf 1080973874818842696) (lf 1044926379994775590) (lf 131404458746023)) (node (lf 100344827885064449117683724) (lf 9150503890549486485550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735787) (lf 1130494775330652172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433743) (lf 3482023) (lf 972867688995258382) (lf 1433743)) (node (lf 11437512784544503578662) (lf 1144037459110920227) (lf 13289062470) (lf 11437512784544503578662)) (node (lf 8191327264458147414166) (lf 9150593965840568942644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028021) (lf 85222218366998) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1288081174635397134) (lf 900814488306475052) (lf 972885281584218132) (lf 1288081174635397134)) (node (lf 1548349) (lf 1116985074618368040) (lf 16510550134) (lf 1548349)) (node (lf 2089183) (lf 963875879145603136) (lf 2089183) (lf 2089183)) (node (lf 1121531563521802424) (lf 16845832300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 57727649128457) (lf 963869287243235380) (lf 1098960780235767830) (lf 57727649128457)) (node (lf 1026932878649893058) (lf 8265060173910305767468) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 1080981565829988436) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 138004682096748) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 6051171644292049518604) (lf 4764917767)) (node (lf 62126769446957) (lf 1117004868713644108) (lf 11140726822) (lf 62126769446957)) (node (lf 130856783528134) (lf 9298167915131978907694) (lf 130856783528134) (lf 130856783528134)) (node (lf 9372026984762366017710) (lf 1098963530625744908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 3473789) (lf 1071934784022380558) (lf 1220629)) (node (lf 135802505322647) (lf 7527046293573482151976) (lf 9002902928456405270596) (lf 135802505322647)) (node (lf 761931) (lf 900819986669961270) (lf 761931) (lf 761931)) (node (lf 66528440148023) (lf 1071946881670430756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078338053) (lf 1116987276527599660) (lf 1098997066267262996) (lf 29140078338053)) (node (lf 16980091053) (lf 9372080988917983051816) (lf 16980091053) (lf 16980091053)) (node (lf 843811) (lf 9372026958916594040896) (lf 843811) (lf 843811)) (node (lf 139105000128732) (lf 1130534361507938372) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1044936279962452104) (lf 100066497560630) (lf 972868789983297572) (lf 1044936279962452104)) (node (lf 8486466154191170060422) (lf 9298167914032467279916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 9371954913417183887446) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 6124985639985762959368) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 7231871349203642138632) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 105558753960000) (lf 12349374500) (lf 90673421238059478307651620)) (node (lf 128106595147913) (lf 819750795330633774) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 747682759421771784) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11342520453) (lf 3375457) (lf 76971183046668) (lf 11342520453)) (node (lf 64324987412517) (lf 138546787287107) (lf 1044943972181000240) (lf 64324987412517)) (node (lf 102158438002440724053245970) (lf 9150449850652492824628) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974504) (lf 101165472841748) (lf 1974504) (lf 1974504))) (node (node (lf 712727) (lf 864783491928686632) (lf 972867689397911572) (lf 712727)) (node (lf 1116994424628740264) (lf 7896026211044618059816) (lf 13288210502) (lf 1116994424628740264)) (node (lf 1663131) (lf 8855401025763917086774) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 1130537658029604902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 25841275035655) (lf 95668451049518) (lf 747680004737122326) (lf 25841275035655)) (node (lf 1441187619047702576) (lf 9371756731943835041836) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258181) (lf 9150593976835685220424) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 127553751547984) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 1044936277747367944) (lf 1409359877)) (node (lf 61026184060967) (lf 1144021520621748288) (lf 118758262538276) (lf 61026184060967)) (node (lf 1679437) (lf 7527172397661583638574) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1071941932593037320) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11610988677) (lf 3342697) (lf 1044912086612508684) (lf 11610988677)) (node (lf 134702322458773) (lf 1144031961552699459) (lf 130849266565168) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 963869282075836468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867093) (lf 10403086356) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18790645768) (lf 1144021519011135528) (lf 1098959680723877908) (lf 18790645768)) (node (lf 2056381) (lf 9150485872852442087464) (lf 1099005860212703312) (lf 2056381)) (node (lf 1826911) (lf 8265042170506912530496) (lf 1826911) (lf 1826911)) (node (lf 136905775554793) (lf 138005084799024) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8486322021408760414342) (lf 864790095440904244) (lf 101165136969750) (lf 8486322021408760414342)) (node (lf 1728707) (lf 9150449846254446313516) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 9298122895628379537484) (lf 7986815079) (lf 7986815079)) (node (lf 3195149) (lf 138005085618292) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 9127460872) (lf 11074183301)) (node (lf 1071952929991475342) (lf 1144024267454660680) (lf 101166210482214) (lf 1071952929991475342)) (node (lf 121509793800333) (lf 1008901980485746734) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 882790748511567884) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155209) (lf 3277175) (lf 9002749776382260445198) (lf 1155209)) (node (lf 101717107957927) (lf 1117024662070427760) (lf 130854232637520) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 10403102742) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 918841537910636588) (lf 107762072190996) (lf 303139)) (node (lf 8389140541) (lf 8855401018067335692328) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818524) (lf 1135012667535818816) (lf 193520556818524) (lf 193520556818524)) (node (lf 1024123) (lf 2056376) (lf 1024123) (lf 1024123))) (node (node (lf 128104447402149) (lf 1008905279020490804) (lf 1108004265656238102) (lf 128104447402149)) (node (lf 1026932878448541828) (lf 963864884029325356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 1080987063388209236) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 2056300) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3342675) (lf 828743704692031500) (lf 11208302727)) (node (lf 11216124835161333661736) (lf 1135019269370642508) (lf 11140956198) (lf 11216124835161333661736)) (node (lf 130856783495310) (lf 9372026949020989390894) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946225) (lf 138001058480142) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 434197) (lf 3383707) (lf 127552879132686) (lf 434197)) (node (lf 9076653869361651925142) (lf 9297933724652820332584) (lf 107759387934788) (lf 9076653869361651925142)) (node (lf 680011) (lf 9298059833138968330294) (lf 680011) (lf 680011)) (node (lf 69826975162423) (lf 91267719888934) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88255274414894044026257412) (lf 1144008874291871788) (lf 9003056024455457079316) (lf 88255274414894044026257412)) (node (lf 532543) (lf 7527055302971760164908) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 918844280784126024) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 13154345028) (lf 2089087) (lf 2089087))) (node (node (lf 90068884478223274941366282) (lf 1008906378532012067) (lf 9076545771971115532324) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 9298276023513268551766) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211559) (lf 7305577260705321746440) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 91268592222216) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 1008911880586788928) (lf 882795694166409252) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 9150404811357684154414) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 138001058430984) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3490145) (lf 12349177868) (lf 1006739467)) (node (lf 11363716799950764785700) (lf 139646433132611) (lf 7248412720) (lf 11363716799950764785700)) (node (lf 1089988771729391762) (lf 900818887158333492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 891797948303196180) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 918826693899681832) (lf 747678905225494548) (lf 118209782145159)) (node (lf 499763) (lf 9371765736944066543656) (lf 1044943972449714246) (lf 499763)) (node (lf 6510321741) (lf 8855446061760190873654) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363702) (lf 107762541953072) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 56628003266567) (lf 1008901980485607470) (lf 747680008763654166) (lf 56628003266567)) (node (lf 175926223011888) (lf 7896026213243641315372) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315693605) (lf 9372026963314640552008) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 130852286480464) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 972885280778911752) (lf 2483134469)) (node (lf 61026049777679) (lf 109962102210632) (lf 14496858148) (lf 61026049777679)) (node (lf 59928551710733) (lf 8855337970971087274030) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 10402988040) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891447050372) (lf 3244397) (lf 828743704826249230) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 1080987068958376032) (lf 891820490707484740) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1135006070466052148) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329300533) (lf 85222217875478) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 156136825323532) (lf 810742494416699427) (lf 101165002522644) (lf 156136825323532)) (node (lf 2056383) (lf 7896125290236420390952) (lf 15972810832) (lf 2056383)) (node (lf 8523604055) (lf 9371846814931498893376) (lf 8523604055) (lf 8523604055)) (node (lf 136905775456441) (lf 107764488822852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 22542605918217) (lf 918833285130780707) (lf 882787995705966614) (lf 22542605918217)) (node (lf 55531042086981) (lf 900814489111822380) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 9298167931624653324364) (lf 7449927751) (lf 7449927751)) (node (lf 3244303) (lf 138004279427176) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1098997065461956616) (lf 1006706695)) (node (lf 26941189365801) (lf 112155823800387) (lf 12349390886) (lf 26941189365801)) (node (lf 120960038027404) (lf 1144009971320127534) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194287) (lf 85221547048972) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3449251) (lf 91268994875406) (lf 5570207763)) (node (lf 101717107859607) (lf 1135043456478969976) (lf 127555697737832) (lf 101717107859607)) (node (lf 136904298930377) (lf 7379562420672666271798) (lf 136904298930377) (lf 136904298930377)) (node (lf 1135043461982748852) (lf 101166076878884) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1351843) (lf 1008900880973791267) (lf 118757188567060) (lf 1351843)) (node (lf 499757) (lf 9150593959243499175976) (lf 499757) (lf 499757)) (node (lf 15101321433) (lf 9150548936441364922432) (lf 15101321433) (lf 15101321433)) (node (lf 2089211) (lf 138001863278660) (lf 2089211) (lf 2089211))) (node (node (lf 101716168319113) (lf 1135006070465912884) (lf 10067214358) (lf 101716168319113)) (node (lf 12027736542807803314182) (lf 1144008871808499756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 1117024657037197396) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 16375832692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 828744804203675660) (lf 13355835527)) (node (lf 7717953587) (lf 117658683621460) (lf 14497022000) (lf 7717953587)) (node (lf 62128917192781) (lf 7084369478396991160372) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695761) (lf 137998239399950) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5704687637) (lf 3506559) (lf 6124994653782087483412) (lf 5704687637)) (node (lf 106115288719541) (lf 783718699776720936) (lf 118760410021956) (lf 106115288719541)) (node (lf 1810643) (lf 8265060179407863906358) (lf 1810643) (lf 1810643)) (node (lf 136905775538391) (lf 882796796832153638) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517145063557) (lf 819750793317302307) (lf 6125057705276382412822) (lf 99517145063557)) (node (lf 8523341879) (lf 9150368781461153497132) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 9150503904843137646664) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 1044943975603830854) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11745452171) (lf 1116992774085738550) (lf 891802890870849572) (lf 11745452171)) (node (lf 57729796874309) (lf 7084360467899201519662) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803301) (lf 9298240000213807661152) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375401) (lf 81372987424776) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 738665108900970504) (lf 286725)) (node (lf 59926403964941) (lf 900825483422728227) (lf 11006246948) (lf 59926403964941)) (node (lf 12101532526851584983048) (lf 8264952088618760306734) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 128108474212521) (lf 9372063014101892137072) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2751537159) (lf 3359067) (lf 7231862344203410636812) (lf 2751537159)) (node (lf 12148170899) (lf 123158389325908) (lf 891820483057057840) (lf 12148170899)) (node (lf 1513271053890756684) (lf 9297978767246163886132) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13577312605488510992432) (lf 1130534357884059662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966046916740) (lf 774711505823563816) (lf 8559964871516177481748) (lf 98966046916740)) (node (lf 136901614297257) (lf 810740297540993064) (lf 13154222148) (lf 136901614297257)) (node (lf 1827019) (lf 963870381587464246) (lf 1827019) (lf 1827019)) (node (lf 136905775440087) (lf 138003206160422) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6641602578041397330052) (lf 900815587817930787) (lf 972867689532129302) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 7379508371979579588652) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1080973869248577608) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 1130537660177088582) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1335435) (lf 3408183) (lf 118756382998536) (lf 1335435)) (node (lf 103365704237196) (lf 1116998271643877440) (lf 972886382169604132) (lf 103365704237196)) (node (lf 1044953874296242312) (lf 864786791604420654) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930667) (lf 137997836746760) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5167489035) (lf 3260771) (lf 118756651696140) (lf 5167489035)) (node (lf 134702322573477) (lf 1080981571400237142) (lf 14496399408) (lf 134702322573477)) (node (lf 12544308438262509879316) (lf 9371846808334429126708) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 138003206012948) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117659959222406) (lf 1008898686447255592) (lf 9002758786880050085908) (lf 117659959222406)) (node (lf 1007679) (lf 8855301938875533361192) (lf 14496399440) (lf 1007679)) (node (lf 761941) (lf 9298239977124063477814) (lf 761941) (lf 761941)) (node (lf 2039929) (lf 16844980272) (lf 2039929) (lf 2039929))) (node (node (lf 100617059377319) (lf 1135002774548742190) (lf 1044917583901753366) (lf 100617059377319)) (node (lf 565315) (lf 9371765739143089799212) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1008918473160163404) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 2056272) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 972886380290555912) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 963880284506996808) (lf 101166210220070) (lf 91277957943850287122137102)) (node (lf 59928551661581) (lf 7896125293534955274286) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 698140415009931276) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171595) (lf 3342703) (lf 828752500919402510) (lf 1171595)) (node (lf 65424633258007) (lf 1135030262339436640) (lf 1107993272821661764) (lf 65424633258007)) (node (lf 118211661586583) (lf 9298122882434240004148) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 118757658902550) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 157236471185422) (lf 864785690951942188) (lf 12349243412) (lf 157236471185422)) (node (lf 2056363) (lf 9371864816135868874792) (lf 15571026024) (lf 2056363)) (node (lf 17114603743) (lf 9150503900445091135552) (lf 17114603743) (lf 17114603743)) (node (lf 136904835801273) (lf 16846094520) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 26940786647049) (lf 98966985932852) (lf 118757322784790) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 9298059827641410191404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 9372062994310682837068) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 15570526312) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 130851011411976) (lf 2617368583)) (node (lf 62126769446959) (lf 1008918479804039244) (lf 1044926379995037734) (lf 62126769446959)) (node (lf 16040845511) (lf 9371909855430677545006) (lf 16040845511) (lf 16040845511)) (node (lf 140203773452463) (lf 85221547278348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 3391869) (lf 8560181040999756775438) (lf 12013723795)) (node (lf 135801968418967) (lf 6420241649148895789096) (lf 891820483728162884) (lf 135801968418967)) (node (lf 136354476007624) (lf 9298023804341949300790) (lf 136354476007624) (lf 136354476007624)) (node (lf 69827109511255) (lf 1044925283906158628) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 1080958476085649452) (lf 9932767252) (lf 29140078370853)) (node (lf 16980123837) (lf 9372026945722454507560) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 9298167925027583557696) (lf 827427) (lf 827427)) (node (lf 14020088513050675216444) (lf 107762542280772) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1044936279962468516) (lf 900827140072210486) (lf 828753601907441700) (lf 1044936279962468516)) (node (lf 118210990497927) (lf 9371909854331165917228) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 8855446079352376918102) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178789) (lf 972854494452875272) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3506479) (lf 90169080578056) (lf 548875)) (node (lf 59926672416781) (lf 918839882200670272) (lf 1044936279626416164) (lf 59926672416781)) (node (lf 110514274869385) (lf 7084369475098456277038) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 698139315229851656) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9740205152082650513412) (lf 3490139) (lf 90169349013516) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 136347495596099) (lf 1071964470836232240) (lf 16308920467)) (node (lf 5839167571) (lf 7896071253637961613364) (lf 5839167571) (lf 5839167571)) (node (lf 16175186152) (lf 738675560972320788) (lf 16175186152) (lf 16175186152))) (node (node (lf 5838659603) (lf 810740302842593320) (lf 828752501322055700) (lf 5838659603)) (node (lf 136902151184553) (lf 7084369471799921393704) (lf 1044943972181082182) (lf 136902151184553)) (node (lf 2056403) (lf 1135007169977679926) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 1071947981182058534) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113556504708) (lf 918829992434565166) (lf 9002749780780306956310) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 8264952087519248678956) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 8265105225299742343240) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 16845946950) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 882806691161735176) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 1135014321366990912) (lf 108862657576996) (lf 26941189349415)) (node (lf 15772262603) (lf 9150449847353957941294) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1130531058946473992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 1044953870201847820) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 1135024764781297750) (lf 1071984262045827120) (lf 101716973625493)) (node (lf 1761367) (lf 8855355988668131672116) (lf 1761367) (lf 1761367)) (node (lf 66528306159669) (lf 1130534358286712852) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 18790662164) (lf 1116985077504344104) (lf 118757188304916) (lf 18790662164)) (node (lf 1548467) (lf 7896107275837910876200) (lf 1769552) (lf 1548467)) (node (lf 15101305037) (lf 7527172407557188288576) (lf 15101305037) (lf 15101305037)) (node (lf 1693419988264583272) (lf 10402758704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715398561535624495238) (lf 1144009973803499566) (lf 882806692101259286) (lf 6715398561535624495238)) (node (lf 1614019) (lf 7896071249239915102252) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1144026463994544204) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 16846094444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 1044909887320621064) (lf 10000375941)) (node (lf 131403384938639) (lf 1117002669690388552) (lf 1098969576328527910) (lf 131403384938639)) (node (lf 100344827939107644646129676) (lf 9298077843139431333934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194347) (lf 85221546786828) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722761) (lf 3195253) (lf 8560027918612425900046) (lf 9597722761)) (node (lf 11437512784544503578646) (lf 1144037461594194016) (lf 14497022032) (lf 11437512784544503578646)) (node (lf 9076798002144061571222) (lf 9298167918430513791028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205941) (lf 1071941933532561430) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843393) (lf 900827139401121836) (lf 8560172037099036901396) (lf 1843393)) (node (lf 4362575925) (lf 1134999473396285480) (lf 1071984262045859944) (lf 4362575925)) (node (lf 1843297) (lf 1008911876090396736) (lf 1843297) (lf 1843297)) (node (lf 1121531562716496056) (lf 138004682702958) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10920940888539839889416) (lf 963869282075697204) (lf 10066984982) (lf 10920940888539839889416)) (node (lf 918844288368394372) (lf 8855355984270085161004) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577847527) (lf 1117010363385823316) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 134150821412972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3342673) (lf 78074720927756) (lf 4765048839)) (node (lf 62126769446953) (lf 1117004870861127756) (lf 1044953871946678310) (lf 62126769446953)) (node (lf 122059348295822) (lf 9371954891426951331886) (lf 122059348295822) (lf 122059348295822)) (node (lf 1974385) (lf 16845471756) (lf 1974385) (lf 1974385))) (node (node (lf 172051) (lf 3506557) (lf 9530114062) (lf 172051)) (node (lf 135801968320663) (lf 8264916056523206393896) (lf 108864805060676) (lf 135801968320663)) (node (lf 1007709) (lf 7896107283534492270646) (lf 1007709) (lf 1007709)) (node (lf 69826975260759) (lf 11007123492) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88253503491431971867082756) (lf 1135001675037114412) (lf 1108004265522020372) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 9298276011418640646208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105000128700) (lf 1130537660042870852) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1400875) (lf 100061195821110) (lf 8560036937906308562980) (lf 1400875)) (node (lf 1646665) (lf 9371954890327439704108) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 9150666042126304673878) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 666607514862911496) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 747672310303211528) (lf 1204357)) (node (lf 90673421184014633310388236) (lf 107215269298240) (lf 7305793448880598712356) (lf 90673421184014633310388236)) (node (lf 128107668906181) (lf 7896026214343152943150) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150634525732254580904) (lf 1130494775062216712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490004101) (lf 3408225) (lf 118756651433996) (lf 13490004101)) (node (lf 64324987412501) (lf 138551552344148) (lf 13288128560) (lf 64324987412501)) (node (lf 16309215443) (lf 9298023803242437673012) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 138001058529300) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 900812295390167080) (lf 9002749779680795328532) (lf 5838921751)) (node (lf 1116998273120780456) (lf 8264961092519480180776) (lf 1044953874094161990) (lf 1116998273120780456)) (node (lf 9224371956932425629850) (lf 9150548930943806783542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 1130538757541249062) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 56628003282983) (lf 95663149309998) (lf 828753600967917590) (lf 56628003282983)) (node (lf 175926223028284) (lf 7084369473998944649260) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 9298167929425630068808) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 138004279394384) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 101164197445640) (lf 2483101701)) (node (lf 61026184060943) (lf 918844280247222307) (lf 1071975469576732708) (lf 61026184060943)) (node (lf 44535388921925) (lf 900815588623450158) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792429613) (lf 1130534357481406472) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13758472325) (lf 3359083) (lf 127552744914956) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 1144031966183538774) (lf 884784) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 1008905279020630068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727597867061) (lf 16845537300) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269907) (lf 783720896249823267) (lf 9932505108) (lf 1269907)) (node (lf 1564851) (lf 9298059825442386935848) (lf 15570108496) (lf 1564851)) (node (lf 6510338135) (lf 8855337980866691924032) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554777) (lf 138005219033136) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8486322024707295297670) (lf 864790088998453300) (lf 1071957876451164182) (lf 8486322024707295297670)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9371909871923351961676) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 1769595) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 1044953869933412360) (lf 13221666949)) (node (lf 1071961176664260750) (lf 1144024264971190339) (lf 118759605190694) (lf 1071961176664260750)) (node (lf 120960038027460) (lf 1080959575597416494) (lf 120960038027460) (lf 120960038027460)) (node (lf 132507192058031) (lf 1130511268005314572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9530605704) (lf 3375481) (lf 9076536752677232869390) (lf 9530605704)) (node (lf 135802102669491) (lf 1135039058432458864) (lf 1507408) (lf 135802102669491)) (node (lf 123709622509769) (lf 9372026952319524274228) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135043461982863540) (lf 16845553686) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 319523) (lf 94568939421740) (lf 891794095449096212) (lf 319523)) (node (lf 4094074925) (lf 9150548923247225389096) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1144019866924777536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1040507) (lf 891820488761327684) (lf 1040507) (lf 1040507))) (node (node (lf 101716168335497) (lf 1008913530995081268) (lf 14496743446) (lf 101716168335497)) (node (lf 1630279) (lf 1008900880974118956) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1117015860944044116) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 1130537662861443182) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3375445) (lf 7231790286609372577804) (lf 13355786375)) (node (lf 1466419) (lf 1144026466477916236) (lf 130853024677926) (lf 1466419)) (node (lf 1071978770662473870) (lf 9298276001523035996206) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 882790748645785614) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 696341) (lf 3408255) (lf 9530343438) (lf 696341)) (node (lf 9076626847213796245654) (lf 9371720700947792756776) (lf 1098986069003206724) (lf 9076626847213796245654)) (node (lf 1007699) (lf 9371846809433940754486) (lf 1007699) (lf 1007699)) (node (lf 69826975031351) (lf 137999849750566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413531813) (lf 1144021519279570988) (lf 127553281785876) (lf 99517413531813)) (node (lf 8523358271) (lf 783720898799976492) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 7896125307828606435400) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529086) (lf 16845930564) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745468587) (lf 1008906383028650038) (lf 91270471270436) (lf 11745468587)) (node (lf 57729796874311) (lf 9372062976718496792620) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404841) (lf 9372062999808240975958) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227943) (lf 666607517010395144) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 101164196954120) (lf 1204359)) (node (lf 95119232770189) (lf 1008911876090257472) (lf 8781532974780047196196) (lf 95119232770189)) (node (lf 1044953874296258756) (lf 9297978763947629002798) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 109412288176133265261412394) (lf 882790748243132424) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2885787659) (lf 3514795) (lf 972885281047347212) (lf 2885787659)) (node (lf 11363716799950764785684) (lf 139651063988308) (lf 130849266335792) (lf 11363716799950764785684)) (node (lf 64327135158293) (lf 8265042163909842763828) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 1130512368053829652) (lf 16443662547) (lf 16443662547))) (node (node (lf 100065692762246) (lf 918841537642201128) (lf 828753600833699860) (lf 100065692762246)) (node (lf 499755) (lf 7379562412976084877352) (lf 127556637229126) (lf 499755)) (node (lf 8389402717) (lf 9150593966940080570422) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968232630) (lf 138001863180336) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88858040197222780681601030) (lf 1008913530592428078) (lf 9076545764274534137878) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 8264961094718503436332) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 9298276015816687157320) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 138004682096720) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 882780301003620360) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 109956800512067) (lf 8781695104366632828964) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 9150485876150976970798) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 16845438984) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3309933) (lf 6051207674188580175886) (lf 1171471)) (node (lf 9002857884217955877012) (lf 1117015860944044067) (lf 107764488208452) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1144013269855010868) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329169461) (lf 101165137092630) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825651220) (lf 810742501865848876) (lf 118759605043220) (lf 156136825651220)) (node (lf 1466539) (lf 8265060171711282511912) (lf 16375513168) (lf 1466539)) (node (lf 778327) (lf 918839882737614912) (lf 778327) (lf 778327)) (node (lf 136905775325369) (lf 138001864130628) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112241189) (lf 918833290969448500) (lf 972885281718435862) (lf 57727112241189)) (node (lf 46734412128261) (lf 7896107278036934131756) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 9371954907919625748556) (lf 7449927719) (lf 7449927719)) (node (lf 3326223) (lf 1071984265065775208) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1543577607) (lf 3408201) (lf 14496628744) (lf 1543577607)) (node (lf 35737416622125) (lf 112163272949836) (lf 882796791798988838) (lf 35737416622125)) (node (lf 990904631520952460) (lf 8265105211006091182126) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 118757658820620) (lf 17114718443) (lf 17114718443))) (node (node (lf 3422740499) (lf 3539321) (lf 78070694674446) (lf 3422740499)) (node (lf 135802102669479) (lf 1144050655733727352) (lf 1071984267011932264) (lf 135802102669479)) (node (lf 123159866687688) (lf 864791189650931766) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 138001058660388) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1008900885470511148) (lf 1044916484390387732) (lf 1368227)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 9298122889031309770816) (lf 15101305049) (lf 15101305049)) (node (lf 2056435) (lf 118760410406980) (lf 2056435) (lf 2056435))) (node (node (lf 128105521160357) (lf 1144013272338382900) (lf 130851950936086) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 8265105209906579554348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1135039055815114836) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440927) (lf 16846323828) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 82472767504396) (lf 11208417415)) (node (lf 3691405331) (lf 117653516222531) (lf 127555697705008) (lf 3691405331)) (node (lf 62128917192777) (lf 819754093865517108) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 138003205963790) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 98966046916740) (lf 3539327) (lf 675621311187435540) (lf 98966046916740)) (node (lf 101717107974313) (lf 7895990182247599030312) (lf 1098997069488488516) (lf 101717107974313)) (node (lf 1810635) (lf 8855355989767643299894) (lf 1810635) (lf 1810635)) (node (lf 136905775538359) (lf 1130511269750145062) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229469349) (lf 819750800632234030) (lf 738672805482364950) (lf 125906229469349)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 9298077857433082495048) (lf 1892547) (lf 1892547)) (node (lf 140204310388927) (lf 1130531063107223622) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15772016811) (lf 1135007172595253302) (lf 118758262046756) (lf 15772016811)) (node (lf 44535120437257) (lf 7379508373079091216430) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 9372026976508780085344) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162411) (lf 828744803935240200) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 828752500516749320) (lf 548869)) (node (lf 33538393350181) (lf 900825489529700416) (lf 882806693040783396) (lf 33538393350181)) (node (lf 12101532530700077023240) (lf 8855247898978539700270) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136905372803273) (lf 9372081028500401651824) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 4899020807) (lf 3391835) (lf 7305649320498383061004) (lf 4899020807)) (node (lf 16308936883) (lf 131948912214083) (lf 107757508788272) (lf 16308936883)) (node (lf 1513271053890756680) (lf 9371765743541136310324) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 13577312605488242360368) (lf 1130538755930636302) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12080816260) (lf 878296496611885096) (lf 82473304375316) (lf 12080816260)) (node (lf 106115288703145) (lf 8264952085320225423400) (lf 130855037943876) (lf 106115288703145)) (node (lf 2056415) (lf 1008906378532257846) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 1130531060959739942) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8412526040113757855906) (lf 900815593925050414) (lf 8560027923010472411158) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 7527082324569524437036) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1117002666804412488) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 1130538759688732742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1044909887320358920) (lf 1597579)) (node (lf 846771849111306380) (lf 1116998268757762112) (lf 8560181053094384680996) (lf 846771849111306380)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 118757658787848) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3020005381) (lf 3309923) (lf 76973062357004) (lf 3020005381)) (node (lf 103916265447589) (lf 1117010366271782998) (lf 134154915053616) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 918833285667848244) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 1044920335634071572) (lf 2007157) (lf 2007157))) (node (node (lf 1543675913) (lf 1008898681950724136) (lf 101165002260500) (lf 1543675913)) (node (lf 417835) (lf 9150449844055423057960) (lf 130856380121168) (lf 417835)) (node (lf 8389369933) (lf 9372026953419035902006) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393833) (lf 16846094384) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96218610196615) (lf 1135002771931029550) (lf 82470620233750) (lf 96218610196615)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1080976068271833164) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 127557845606504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 9002902895471056437256) (lf 10000343173)) (node (lf 96218744414351) (lf 1008916274136809507) (lf 91264834207782) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 8265060175009817395246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291503) (lf 738675560435449868) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222791) (lf 3375473) (lf 7231862345302922264590) (lf 11745222791)) (node (lf 65424633159703) (lf 1135030259721961539) (lf 13154844740) (lf 65424633159703)) (node (lf 135804116066455) (lf 9371909858729212428340) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 118757323137046) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 157236471513110) (lf 878307491996762156) (lf 7305793440084505690132) (lf 157236471513110)) (node (lf 2056347) (lf 1008898681950863400) (lf 1769580) (lf 2056347)) (node (lf 1827031) (lf 9298077853035035983936) (lf 1827031) (lf 1827031)) (node (lf 1121531563521933528) (lf 138004280049768) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727649128485) (lf 98961684193332) (lf 82470620495894) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 9371846803936382615596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 9372081008709192351820) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 16846225512) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3178833) (lf 134149546344456) (lf 4764852231)) (node (lf 35737416605737) (lf 1080976073842098252) (lf 91266713518118) (lf 35737416605737)) (node (lf 14966907023) (lf 8855446057362144362542) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 1071941932861472780) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3416479) (lf 108861181181966) (lf 14161207443)) (node (lf 105015642742935) (lf 6715389554328785485864) (lf 972886384317087812) (lf 105015642742935)) (node (lf 778333) (lf 9371810780636921724982) (lf 778333) (lf 778333)) (node (lf 69827109511223) (lf 1130531060825522212) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 24741763391493) (lf 1080971124496269356) (lf 1044953870738718740) (lf 24741763391493)) (node (lf 12685058221) (lf 9298275998224501112872) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 9150666030031676768320) (lf 876647) (lf 876647)) (node (lf 14020088513050138345532) (lf 138001863508036) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1044928033423917192) (lf 918834384642424867) (lf 7231871364596804927524) (lf 1044928033423917192)) (node (lf 15503909063) (lf 8855446056262632734764) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487820840) (lf 9150593984532266614870) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 972855593964519432) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 747672308155727880) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 918841539252813888) (lf 101166076493860) (lf 59926403915789)) (node (lf 128107668906183) (lf 7379517380278345973806) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063176) (lf 738675560167014408) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11342520455) (lf 3539291) (lf 747674507178983436) (lf 11342520455)) (node (lf 8929043885775664726162) (lf 136352529055828) (lf 13153894448) (lf 8929043885775664726162)) (node (lf 7718232147) (lf 8265006135112823734324) (lf 7718232147) (lf 7718232147)) (node (lf 1974510) (lf 747682760227078164) (lf 1974510) (lf 1974510))) (node (node (lf 188423) (lf 819747502097350696) (lf 7231862348601457147924) (lf 188423)) (node (lf 864792845495992488) (lf 7527091329569755938856) (lf 108858899562566) (lf 864792845495992488)) (node (lf 1728667) (lf 1144014369366638646) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 1130534359494672422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368103) (lf 918829986596020270) (lf 9076536757075279380502) (lf 1368103)) (node (lf 1581121) (lf 8855247897879028072492) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 8855401035659521736776) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 14496784464) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3391803) (lf 101164197216264) (lf 1089541)) (node (lf 26941189349391) (lf 1144019869408149568) (lf 11006509092) (lf 26941189349391)) (node (lf 1925323) (lf 9298023799943902789678) (lf 1925323) (lf 1925323)) (node (lf 68727060930605) (lf 85221278842888) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988683) (lf 3228009) (lf 118756651925516) (lf 11610988683)) (node (lf 134702591025317) (lf 1135024762163740739) (lf 1099005860212703280) (lf 134702591025317)) (node (lf 65426780905495) (lf 9298077846437966217268) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 1107970730417373204) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153933104447496) (lf 1134999476013858856) (lf 1044916484390125588) (lf 153933104447496)) (node (lf 1548459) (lf 8265042157312772997160) (lf 127550597431376) (lf 1548459)) (node (lf 16980386013) (lf 900825484228100160) (lf 16980386013) (lf 16980386013)) (node (lf 206716307161192) (lf 16845209648) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8486322024707362447522) (lf 1144021519413788718) (lf 101165136740374) (lf 8486322024707362447522)) (node (lf 1630403) (lf 8265006130714777223212) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 8855401037858544992332) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 130856380489838) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 74774039101448) (lf 11074117765)) (node (lf 855780147877691534) (lf 1117002671837872200) (lf 11140464678) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 9371864819434403758126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192090799) (lf 137998104920076) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1171597) (lf 3277173) (lf 738668411462385678) (lf 1171597)) (node (lf 11437512780695877238806) (lf 1144037459110920259) (lf 127555697705040) (lf 11437512780695877238806)) (node (lf 9076770979996205891734) (lf 9371954894725486215220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 1130534358420930582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1835200) (lf 918828892922937388) (lf 882786898073387028) (lf 1835200)) (node (lf 4362575917) (lf 1144006672785244200) (lf 15570141288) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1080969471202066496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121530463204868280) (lf 138005085356148) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 101716168335525) (lf 963877534721294388) (lf 1044953870872936470) (lf 101716168335525)) (node (lf 8412634141899923931268) (lf 9150503889449974857772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 1135024762163740756) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 138005084799084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3227987) (lf 6051198665889813790732) (lf 9597689991)) (node (lf 11216124826914795126824) (lf 1135019267223158860) (lf 14496874534) (lf 11216124826914795126824)) (node (lf 130855441318030) (lf 9150666020136072118318) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946281) (lf 1130494775464869902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3556941843) (lf 3539325) (lf 118756786143246) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 8855211866882985787432) (lf 118760409792580) (lf 7010591510958326464662)) (node (lf 778323) (lf 8265042165009354391606) (lf 778323) (lf 778323)) (node (lf 69826975260727) (lf 16845668388) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274378863047984037892) (lf 1135001672419401772) (lf 14496727060) (lf 88255274378863047984037892)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 9372062987713613070400) (lf 1892581) (lf 1892581)) (node (lf 139104999932092) (lf 1130538759554515012) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 3154485291) (lf 963870386754863158) (lf 747687705345048612) (lf 3154485291)) (node (lf 44535120453701) (lf 9150666019036560490540) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205353373736) (lf 9298239994716249522262) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326245) (lf 828743704423596040) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 972868788104249352) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 963875884313002048) (lf 972885282657959972) (lf 90673421238059478307651596)) (node (lf 119310502109321) (lf 8264961095818015064110) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579047833768) (lf 85221278351368) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13490266249) (lf 3440993) (lf 9395634188) (lf 13490266249)) (node (lf 64324987297813) (lf 139646433132579) (lf 14496170032) (lf 64324987297813)) (node (lf 14430134419) (lf 9371810779537410097204) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 882790749048438804) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 900827139132686376) (lf 9076536755975767752724) (lf 5838921751)) (node (lf 1116998273120764072) (lf 8855256902879259574312) (lf 118760544239686) (lf 1116998273120764072)) (node (lf 1810525) (lf 9298122883533751631926) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 16845684774) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 56627600613383) (lf 963877534318641198) (lf 747680006884605974) (lf 56627600613383)) (node (lf 1441187619047702576) (lf 7527091331768779194412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 9371954905720602493000) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 10402758736) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 12349145096) (lf 4630585349)) (node (lf 25841409253391) (lf 918844288233209928) (lf 1098997067341004836) (lf 25841409253391)) (node (lf 44535388921869) (lf 7896107279136445759534) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930162339885) (lf 1130537656016338952) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13758734477) (lf 3391851) (lf 9396125708) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 1080987066810892384) (lf 15972810800) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 1080962874132299828) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306044981) (lf 738675561106538518) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269899) (lf 783720904101576748) (lf 882806691967041556) (lf 1269899)) (node (lf 1564843) (lf 9371846801737359360040) (lf 130849266565200) (lf 1564843)) (node (lf 8523620447) (lf 9150485886046581620800) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554745) (lf 1269808) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1384489) (lf 900818892459933748) (lf 1107986673470193686) (lf 1384489)) (node (lf 46734412161093) (lf 9371810775139363586092) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 8855446073854818779212) (lf 7047274535) (lf 7047274535)) (node (lf 3162383) (lf 2056408) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 118756383490056) (lf 13221798021)) (node (lf 1071961176664227982) (lf 1144024269602144328) (lf 1044936279760633894) (lf 1071961176664227982)) (node (lf 990904631520952460) (lf 1116988373153251374) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 891797947766325260) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 3408249) (lf 90169483231246) (lf 1204243)) (node (lf 105015777091751) (lf 1135039060579942512) (lf 135254427238518) (lf 105015777091751)) (node (lf 136904298930391) (lf 9372062981116543303732) (lf 136904298930391) (lf 136904298930391)) (node (lf 1117027414004498612) (lf 747687708499165220) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 352291) (lf 94563637682220) (lf 8560181044298291658772) (lf 352291)) (node (lf 499765) (lf 9371909852132142661672) (lf 499765) (lf 499765)) (node (lf 193520556818512) (lf 8265105220901695832128) (lf 193520556818512) (lf 193520556818512)) (node (lf 1007723) (lf 1130512371275055172) (lf 1007723) (lf 1007723))) (node (node (lf 128105521160359) (lf 1116991674574110772) (lf 1044917584170647574) (lf 128105521160359)) (node (lf 12027736550504451858498) (lf 1080958476085788716) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15503777959) (lf 1135030259721961556) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 1130538762373087342) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 81373255860236) (lf 10134610055)) (node (lf 3691421747) (lf 1144026463994478659) (lf 107764488110128) (lf 3691421747)) (node (lf 53331750395977) (lf 9372062977818008420398) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 1130511268139532302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5704687637) (lf 3441023) (lf 130851414065166) (lf 5704687637)) (node (lf 9076653869361651826838) (lf 6715398561528040243240) (lf 13153992772) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 918834385179476022) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 113038991888536552793096246) (lf 101166211096614) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 95119098552453) (lf 810743593928343587) (lf 9932996628) (lf 95119098552453)) (node (lf 4228309039) (lf 8264925065921484406828) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 8265060189303468556360) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 108862053679174) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11611234443) (lf 1008906378532118582) (lf 101166076002340) (lf 11611234443)) (node (lf 44535120453641) (lf 9372080991117006307372) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 9372081014206750490710) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 972858892499451912) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 882780298319101960) (lf 1335431)) (node (lf 846771849111306380) (lf 1008913531800387648) (lf 9002893903664964468772) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 9371765740242601426990) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 1130511267736879112) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3539297) (lf 107761535320076) (lf 9597722763)) (node (lf 11363716799950764670996) (lf 1008923970718318659) (lf 134148203872304) (lf 11363716799950764670996)) (node (lf 64327135043605) (lf 8855337974269622157364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 85222083919892) (lf 16577880275) (lf 16577880275))) (node (node (lf 117657878806662) (lf 107213658685480) (lf 7231871355800711905300) (lf 117657878806662)) (node (lf 1007677) (lf 864783493069537320) (lf 13288439878) (lf 1007677)) (node (lf 794717) (lf 9298167919530025418806) (lf 794717) (lf 794717)) (node (lf 9150697582724241866934) (lf 108862053597232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811084653856798556166) (lf 1080959579020197934) (lf 91269531746326) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 8855256905078282829868) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 9372062992111659581512) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 138005084799056) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 9002893888271801679880) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 109964249694280) (lf 9076843009546522525732) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 9298059828740921819182) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929839) (lf 698136016963354636) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3154239499) (lf 3342701) (lf 82472901722126) (lf 3154239499)) (node (lf 9002857885867424645268) (lf 1117015860944044099) (lf 118760410644548) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 8265105214304626065460) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389332) (lf 1130511268676403222) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 156136825651212) (lf 819749693805658147) (lf 1044936278552674324) (lf 156136825651212)) (node (lf 1466523) (lf 8855355982071061905448) (lf 16509747280) (lf 1466523)) (node (lf 1040479) (lf 7896125303430559924288) (lf 1040479) (lf 1040479)) (node (lf 136905641238745) (lf 138001998348358) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 26940786663433) (lf 918833285130903604) (lf 8781532967083465801750) (lf 26940786663433)) (node (lf 97926681115943860034904130) (lf 8265042159511796252716) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 9150666036628746534988) (lf 7986798663) (lf 7986798663)) (node (lf 3391763) (lf 1130534363923857512) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 1044909887589253128) (lf 2617319431)) (node (lf 62125695688749) (lf 963882481382768716) (lf 107763280150566) (lf 62125695688749)) (node (lf 120960037978252) (lf 8855401021365870575662) (lf 120960037978252) (lf 120960037978252)) (node (lf 140203773485231) (lf 138003205947404) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10109185075051545919507) (lf 3187075) (lf 9529851918) (lf 10109185075051545919507)) (node (lf 135802102669463) (lf 1144052854756982908) (lf 15570763880) (lf 135802102669463)) (node (lf 136354476007638) (lf 7896071254737473241142) (lf 136354476007638) (lf 136354476007638)) (node (lf 69827109511283) (lf 882795697320525860) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1400995) (lf 1008900880973979692) (lf 81371108868116) (lf 1400995)) (node (lf 1024061) (lf 9371954888128416448552) (lf 1024061) (lf 1024061)) (node (lf 123709958095064) (lf 9371909865326282195008) (lf 123709958095064) (lf 123709958095064)) (node (lf 2056427) (lf 138003206406212) (lf 2056427) (lf 2056427))) (node (node (lf 128104447385737) (lf 1144021519816441908) (lf 134150485868566) (lf 128104447385737)) (node (lf 12027736550504384708614) (lf 8855401020266358947884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 1144046255204073556) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473695) (lf 16510050422) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 6125057699778824273932) (lf 13355901063)) (node (lf 7717969971) (lf 117660831105108) (lf 12348915760) (lf 7717969971)) (node (lf 12396716473473078755400) (lf 7896026217641687826484) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722499121) (lf 1130531059349127182) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10000416900) (lf 100066497421366) (lf 828744804740546580) (lf 10000416900)) (node (lf 136901614297269) (lf 8264925063722461151272) (lf 14497120324) (lf 136901614297269)) (node (lf 2056413) (lf 9150503894947532996662) (lf 2056413) (lf 2056413)) (node (lf 140204444672231) (lf 1130512369261789222) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125905424130181) (lf 878301994572759086) (lf 828752501456273430) (lf 125905424130181)) (node (lf 8523341871) (lf 9371729710346070769708) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 9371864833728054919240) (lf 1892515) (lf 1892515)) (node (lf 1148555360443678942) (lf 108862053908550) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8633859947400709554314) (lf 1135007169977540662) (lf 1044925280483147812) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 7527082325669036064814) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 9298276029010826690656) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244331) (lf 675614716265152520) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p37196 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17241d7947ca99b1574272547d881e51f2a65c3a7058e522ca5894a5a94a215aa64c45308a21452a63c55b09c553162dd83daa83350643fc42e98df2162a171c2e305d20d22a61c4ad09c1228e47088a30ad953060ae81b2a97f214ca1f54af8b4a52baa5ec2dd036552ee1d28037078952e625682c1024552be1d694aea96f170ca1054b58f9e1f6aa15d42b109152ce0aa85c1058e0682a57c055295d52c60aa85c303414f962e593e4a95f10541e854ad809a5012459c8b30ff14dbe008802126dd52ae9d98852a953108427254a78022007407f54a591221fdaa51c50508a95286a2b8846a93f1604335549d87b6526ea0688aaa93308cc0cf54978f5e506641c885907b50f661d383d889a30ebc2069418899f133c28184d0a92b1a6c2d4858aa92713941f084dea92316a4a0d548f875a4dbaa46c2c728ed22ce41c88b30bcd522e2df84af07b91eb644887aca91301c404c42f78ba601d41f542f585ea0cd417b54878b461cfc30a54858b461d0430a547782aa51daa41c04900ea0262a40c7f50f7723443dd547f8b0e15eca3ec4c107d551ee00a8011023951e6008811ea8ef16dc03481a0a8eb1a6c39b871e857f1c04381812085770afc19682baa8e74d7c0a354718a8e0f8426453b181024ec2a37c54b0cae1dfa9dfc38d277d51b6a368c9506ba2e0aa36c353069a0d3c5c8412589fe13e41c587828243049400e8120a8d71c0c9f0546982b6013c0c253f986e614e49fc46db885611b236ac6db0ae61b52a33c8eb100b232c40254658d6a1ae46a954638b6a17aaa30c5a90da5517e1c482eea8bb038408f545b8ade4d9e2b8866aa5a74b3c969866f25a1090e121875526cd516641c88b2a8af237c42883da82df054c01d820f02dd51560708102a8a70c1c15b4721a7220d24350828e8e3b1c742bd8720a8a34a6c94e866f25315056194941511c5513e0ae81b58baa06d2a26c3852785512e1d6852d07a520de47e8329108a20daa24c2cd288f23dc413c8db104d51161d685ad07a5510e16f84ca919b2384466544182be07dc016542180c25082a1fc5c307b70e9c1ed543d874e01b41ee48cf9186233aa1dc283069150e602a80fea86f05742e8858aa86b4dac3d3543381ce12ec24d54318a8611b2a17c1d50ba201cc0d8542d811a1f9e3f3942b91c21ea2a14c8af1023234440854278bd2067ca12d36b1155203e46f880ea84750344335421874e0f6c046885111be1e9a478c8f111e621d2a0fc1f5049d507625088e910f3236c43c541b875a105ca0cc04b07a11a7e2c5875d0d3e1452a0bc5c50c215056479882c91cb054c9d481728f3723943cd9413912a154aa08c35107292366395879d8f3a23621e1c3a50785503e01d804320e90f5e1d383d6a81b237c428540b82a605ba3b1c7530ec51a763ae869ca8130e942c983fb0785501e3da87e88d3b1a7428a540581c203fa9fcd3f90aa5500e3ad85490e2a1e0aa00c78105ba095a9ffc3790222051a9fec6070d254f761b893dca7f70d7431c8766a7f30e5c3b7c89b113a2102227c75b06ca14bc3b7444b889613ac22753f78eb60e1c3c253f5896622043ee53f38a621dba9f8c42f0ebe152c32e8785066e188a080c101002a041a9f7c15b009216ac15781db03151e3e02a83cc8f1b003c3c7878ca7db15543bc93eba6ba224a3e2c8db0f894fa61c68786a7cf16941e553e582ba0b6c0eb81b2a7c716540b753e187161e029efc28305e14f761a98396a7b7237c45553d981c2048a3c3c75b0f0d4f5e1d6815b00ae00b29eac7ef11594eae2d68057079d2136448884c8fdf23843f347998f321fba050c13701411f669d587d8a7a714b49e8c42b08ad4f3e295851f17d54f169e287d8a79b18f412a47a58fb21e944498554a7971d6c0da85d10baa1e1a9e4c15d03694f1e070811ca78b23cc44953c383ea09529e0d3ad0aa94efe3ad854b0cd21e129dec15d0bae06d29ddc84b0f6b23443da48bb91a222ea410c69b0da11e8e3d18820a77314bc9dbc369276b1d643b753b391c221229d8c5d7036521f6479887ca75f1f3c44a480391ce200a9d6d36511294eae47988e291031e7444053a9909a22443f653a78a6211729d2c363271d4e8e3068424a743207446d87d08f031d6c3c0539f90922384456539d8d6a0d643b2539b903a236c474539983ea094230cc5c70c1d185e30b856f0c314e5e3d088eca72b028c9c748c98b9a1c6a463c8f111e6231a3cfc79f11914e061ad9380a7274d74471538b86ae4e2a12cc2f9067a09629c8c15f02c20d229c7c1f504494e362ef8686a6e31d4c9b8538b8ea614ac35a8764a7134de41ca5387907a1f3e47387ce8ffb4de41c9478b8f161ff40f9538582ea0d9c10f481b91ce206a9c1c3b1076614529c0c52b0c5e1d9a9bfc28326fb07d41b38348a6f714ac09e5379a6ca20f29bbc7a510fa12ca9bac37106de303a9b9c27705994dc62958764a6df16a41e8536d8fca4dae46f87f0a6d342a41cc48438f46210a450c78b114215b29b3c77911f2202e465880a900f23cc403536591ce23929b1c83b26c323cc3ec535f91f61f8644e87e0a6bb23cc478535b814608929acc32d05e14d5e1b38220a15323c4479883a8f431e843ea439ba14e424c33990a887330e6c18c8398a6ab147c9a9c3510279156629c8373028d155e2ac84e70aad) (ReplayFast.packedGroup 6 0x15bcaa394fb2aaa54cc26e855b0d221dfc238812108560b6418282fd079e095ca9d9117046254f288bcc5f18e6301c63780f30dca445aaaad22f00e20fac2b794e12a71554e8fe90cb23d655460328231033e1fd43dd80c301364222a9ad551219a432486086812a6a50faaa8d54d090e219c9b5940d2aa2489ca1f91ecaaa3553c8f495292a11553e03282310b6e067aaa6c8e70d0247b446f9530aa9721ac24355498b2617a2aa3c5cf07d555160ea9543a41a0fd49045541a19a0fd4864553fa3f60fd48ff553da19a0fec863553ba3da0fec8f35539a3fe0fec8fc55378b6a1a041ed9535a846121aa99c6810cf248f2a98d43f2a5f5294a585359a6b20e82a96c2310136170c9f14569a192421c04d91e923f608c40328569018603843dd81230fea0b040ce552b887e502290cc3f507de4862a71d529219647f4a2291eaa73b4e74a1f50cf8b6a17b445588af281a21ac1ed848300ce41ac22090cea99f00e43c654cb8c061ce439f86a50b155256281850b08d9522e1c482f08ad347ec86491e92222421c0aa823100ca00e404d80c30f721eec3fa819d033e0b042b4812301ae1e32a40c5a529c14426a94910b21724424a22d43f0b8608c49ce5401a6ca222a9fdc09b04764f8e0619481033d4f2e91283f524614e7642c87f1033d4e062e881b0a6ff48941f79216919713e446548f3a9c6068a473d1fb0d02489a470c5430db5237e160812091b7230432448d38bae0faa468c5c907d5232e27e846c9187147c2a948b78716500245ac5b726fd22a602b9444914f05749e548a58ce6533a44ec3ad2929226e03694ca91230e9ca45488f82a64f8a446c75327f51da63a9876882e7054c0b9416d82a605b20b8c15302e10efe1d283be87830e941e043c7874a0f1a0d1c155034506760aa819c87bb0e9c1ee419f82aa067a3bac7550ee91dee3aa877a8eef1d543bb488b8ea64e02422c75327391d963a9876487bf0e9c1ef47678ea61d9a3bcc7550ef11f8e42287e28faf21143eb47cb908a1f2a419c89d1065219644e889a9073227443247c9913a1f223dfc8390f7d1e5e41c87968f7b20e43de47af90721eba3cac8910f29215e448885690c7232c431485f9196217a40ec8db1039221e47388869063239c41847ff91ce1ffa06fc8e701bd1876479861c906b23cc41a482391e6208a40bc8c3102d1e4e46187929113230c46941f391a207ca435c8d110d50a0647082808f6723843d9478991be1e2230ec8b50c39221e45b861c8adb22a42b64885914e15b2439c8a50ad913de44784f690e3222427b486f911613da41ac88509ed20ce44684f69063221c27b449390e6124a417c86f0925205e4388492865320d4194481590620ca2409c83306511ffe41783288503204c14047bf902e0a023c9c815050107ce3ff81f281bf1efc06f400f8f26003a3c8c791001d1e263c4800e8f2b1e5400747978f2e003aa62c067298951fe03f947ea96301b4a5842f7875e0bdaa17c15d285d05be2cd816ea8670ecca19546f8eb651baa1fc06d287d503e01f940ea7e71d649f9478f875a1e3a9f3c3ad27cd03a609a80e88d4b1d7435241ff82be07fa3bfc75b0efd1e0e3ad87828f0b1d6c3c241b182ba06c20d7c15d035d06360ad818c8317056c0c5418782b6061a0c4c15b031106b60ae81ac879b0eb41e643d3875a0f4a311c75f0c451db63ac876c8ed71d643b543eb875e0faa147c161051d126e1d9849a830b056c0c247718eb21dc29b8c35f26e10f3e1d683ce87970eb41e554ff8a9653faa7dc5d329f54f9603e93e4a8070e2ca0153bd81024ef29d5c3ad275554a6033806d2181549e19e833705e15496016857d036152e63db8846a8c707549d8422985220402111c223065e08a2a13c4fd08e119be33785e4a7b7012c2068098a6ff0704a13485188220ebc25f82f6834316d40d093db28c51f561c4937e84971f54194889d106906ce0ea807302ba50bc2e88249049606ca3fcc07303aa52f23f8c8390ff106860aa83a70fe221440d094b907b906ce0d9952385a60d22a90c42b08b5509e0aa82330cee509aa8fd4250bd154760258417291150662da9418a937526c2f4551b8a16134aa8cc22b0185545e16e873d062954560ae82dd0baa06ba154c42b08d5041e1548106a97b0574a5e487791ce21da1e8c3ad07a1544e9c38390aa23055411d819e878b0e941e2550f8e861382a86c1550341542e1b48348a92f16d4a4b41b580fa057417681b4aa1316d41ed55078ac617a29d8c15d276152660aa9498a7630b6c9d8549d8b6a5272a5ec5d52979541602a9404aa0700cc04654598f5e51642f45501a8b21ebaa7fc66927d153f629694f8a8fb01fca3e446788ce1452a7dc3af00fe131c1f543d180aa0f429f6c53727d922e647088b8a9f310ac28a44738096076404c446f88de141423954f78f6253d606187b791be1eda460c8d11181533e1068599088a533aa79c80f04dd53c60238098a9df1924462c7f910722312416c8f3105a0ca2a76c367057953ae2a1855ea9d31a6c38c54e78ac20f6aa72c15d2761538ea4080c2a9c30eb41e854df818653763dd8854a9b7171c30854d98a16141426454d7867a093aa5fc6110b1607f4327825490932124470806d297d203e40787f0a9ab0cbc12754d38a161322a68c42b08e1533e30d863aa8fb)) (q (ReplayFast.packedGroup 6 0x21543c687bb10d600f406191e704c654b4a6e50c191b6019c91783a7024611cc2b488b32ac605542e1943f10a6215442c886b0fe243040698111021611bc0d185c5046202fc840878d007a47e42d294dd0c2610cc3368482a1a316741e250c1a87e21543dd806722fa08c4061809b19db034c83c48db8ad2558c91648b3836e078445991e500ce51148fb48b3aac6078490447f581a6421a3dec113022233b22b4c473024615a485e90c1219a430c0e088f30ad2048c8608473219a430c91781c10d0216dc85e8093011e1ef4864943f10aa503443588ab090655242f484332af6431a3dec1c10b6e01a417b954721aa4344a468233116a1fd42b188da8ad311cc091922f0ad21ef4069957900c623ccaa888b323da41fc8f185b50d020f6c42a886b090611048f748b380c64f2ca1f885902221fc40d1823124091ef62b48473024648bcabc806303ca06dc04980d30f7a22cc1ec8855281a21ac455918723da41fc8f185b52ad21a048f3918b890617a4219957aa30f0444a9848b380c612bca7188b323da47cc8f185b50e7a1a041ed911789c621542a6954a9167045ca9847bda44e47a48fd90870b6e4f8a2b4c473024648bc03a954707d616bc4598099005e012c02280470ad21a4488b95330f79445e03191ff23c647e4840910b02aa0e9404d952b01b25552867d231038247aa2b4d18722f615a40e0917c91e7044c59648b380ea0fac2d7954708e6048c91781b70ad2034c88b95330d221ef60898d8e8bdf08c40cf4569a30e45ec8c58065047619d40cf87f526d6230445595070c9111ce91785690bde430403988d32ab211ccaa045ef824615a485e85ef245e01a43de9563219255642e185a529ba10cc45988f30e8a55fc271861721aa153433684af07be508c24248f38ad24312459c1230ad242f491785ef0f7a078486247bdaa824334a9e807505ee551c2db804b29224354868809921a60b1c3938675036e164445994768ad317bc091922f0ad201cc46988f303b2172c04c81b100960114115956f00c655dc3a284e30c2e1534336922d07de421490d809b08821ef2479c56900e6234c2f7922f219e012c26e9221079915a62f78123245e15a48c6923d01a64644031922d07de54fc3a284e3029a0c5c18a82c12aa642148fc809b23ce170c11888f2aaa70a0ca4885a5295e55fc15e954386560be2a9fd1e5245e17bc2b4918d0246034c8c8922d2aee0e9ca57920502aa018c1189083221a026c06c80392a7755b406147bd8f7a030aa9cc433087e4854a6ec04b0b4a0f3a91ed18d03c2484a8c6c5690bde048c917956100c648f49e5954329ba034c8c6953f2aa2026c11881c101861eec42a83df095e48fc39e84e0a9bb4f2c91781232ac2018c069918d2a7e4f8e04d922aa79716dc2e19226a47b47a41fa91eca443156c36d518da1160fd484345698bde048c917807505ee2344aa383eb0b5e463403193cb0132012c022953b0ad2026c91e823b2b0248fc1fd9220a47b48f41fd921ca79748bc09185ef00ea0bdc468954707d616bc8c680630ade06dc069941b2a7215a404d953b245708c49f1518daad6461c8bd918f2316012ca4880650cea08ec04c918d036e164439388b3033d17be91785ef2456432a2f7c5ef009601cc469809903b24f2a915d22f0bde048c9059553279646142d281e100c6034c8fe9089013655fc91591eb2472170c11884af018653741ef522b8b4a55fc03191e9046255f49159581858e23caabfc5c70e761852abec5af0b82185439d922a8f7b12143de886caaa717bc025807507d602642d781b701a6554aabdc58d079d55e68bd80652306461c8be81c1288955de90483ef240d55d60ae802caae748348f281c123ed55c624f8d72aadf460c1f79180aadb1eec3c8556ba30e0fec8c05569807a16d4a9594ab07b9528601e952b0b6a5282ab3d079230e460c8c085b500ce00f4a50952aa6ff21ac42545efa6fe01d4468921707f648c22f6c5ef0ac217b2ab2c8e70905558e03a88d0aac3461c1fa918284b30e2412c555f867a0be2a94d529218254c4a1f85c310aa216443587f10906098c0d1555d887e0f0aaadc7b90f764ecc42a94e7a9ce0f0aaacd0c907de431aaabc84b10d6120c34090c2aaab1e24423412380e2048c00a811eaaa3489c8f481c123f55516038811eaa6b41fc21f91e6a7f74e7caa45219a84a5522884d207087e420a867d219244e0fec90a4569a1160fec84242d9aa92164c02088ad27660f12091c071013201c409188d1036e07640f091e5218a47dc90485c3046201940cf87f50f76030c04d80d32105048e0388083245e026406981b705b24fec09181d5218a48348fb92090d0216d403390cf07b61c9442a886b090e1534271920a824706dc2b481232a6a55142a6872509c6538a091d1e3024654c488482c127b15516aa290cd2a9b1a048675545aa525534a2290cf23d9048ea9483a72186478c8408155287e54c404d803910b20b043cb80d702454fee0db8109245e0fac46995470b5e445ca9993fb09ba05343488d8f1a6a04c429e83730f824d840a353fba3d64fec865552d8866120a9fdc1b72aa2445e86191e32402420403293fa85b301c404c81b701a648bc16c95452a8254fc2b483f52a5247b4a96908a85b301c4a2e922f00e2034c04c81b711a60fac2d7955303ca) (q (ReplayFast.packedGroup 6 0x48ae01885b10cea48a6a2c808ca44f12f425c8514a403038490045698b6215a2912c86310dd41ae0e9906a88cf118c23352218b7a526290fc1dd0b4e0ab40c5521d8b420f0a90dc5a12ab910b62168622a4330a0c179521780a2520290ac85707b548462078614a41b1d14308520980fa41aa900c2ad01f947ee2eb81b0a3f31a041fa85e8a3e71e243d880aca3df21ac24151ed80ca4f8a8f5c03b0412502a8f4c41b0092077ca4451e790f221c28c6c5ab0315462e141838905e5461e13794290bd9460627c84cca22f012404c51098ade0622866c367271d432e05b8458a18f01cc04c50c18b4e0622845c7ef115a17a2842c1e1013141ae2e585a71dc353040d8818b0faa0622676c5ad031523ce19b82248f231ed43c848e78b5a062246fc049030923062a394d09167151c26448558fde05c23fac5b71165117e2db81c3033d116622c84fd08bd1eee2e1806d04664e723c6d3d1085613e423545658b6a0fd41ed8855281a21ac455918a8ac70934243c5d1279106ce126938082474fec46d4107820e432c0838123082e431c20d90cd245e0fb4069906b087e555c46d41078f1a041c0ec807301a6172c0d8822b0246106420d83ed245e06cc03392172112026c21f803d11e506ce08381230bb6239a083c78d02460fb43fa83d500ce44243fc80d3020e48fc84585bf01360f6c42a87bb018608aca17846e820f48bc3fa806702460fb42da83db281a22ac42a88c110d61eec42991090f1a034c1ea90d72302105cab39117090e1534860810711be1792083c5b501a6158c2b2859319da3b8476f9085243a06cc0238106a22f034c88b518180ce0fb42da83db10aa1eec06991fd2112026c8c080c3246a08aca1751178d02445c840942f013654628c2c3830741460e2a98831112945ee241886910ce4ecca0694e6a21348bc09183ed0fea45ec20b924100ce16d41ed885510d6460c24180d32211460e34091f6a2f745ec918518180ce531411a94dea2f71fd409180670f1a01cc1f685b507b621543dd917b0ba2025c06981b10456030c04d9082a2f70f5423751178d0219d4900508785060ad2520c5d503611fd609183ed245e1fd42088a4111ce034c84388db087e212c43595648feb4894091922f0f1a1fd40ea807301a6175c9d881b1045629044739089230a026c46d806329ea211a3fad20902461034069924102460fb491792050d02481c88487f52105444e0fe858aa21f140c2858470a1af0b6c090507f8a12144c2364ced846a1922473c8e7244e106c91248e78822104c91847b3886a20d23c6d0d702460fb491787b300ce1e348f191eb0836105c8f691e70b6a1a042c983db10aa503443588ab090e17942a688df8e4a137a3c6c7b300ce048c1f6943f10b21fc42e1878d0462068c08887b300ce048c1f6943f10b21fc42e1878d046221543dd80c30136237c676478d8f66048c1f688e722fa41fc20c91f901a650fc429815500ce0e9c840809b007a042c3c6507f82460fb43d9943f10b21fc42e1806707aa481411881a311be0444abc48e7a87e214c0aa8067074e01c406990810136517408f910b01ae533a3d9c12307da48bc3d991e323d2104c20691ed01a6479c340953520fe1fd6241937f11b51ee62cc809b007a083405693bb07851ece91781230f72239c20c921523f60fb43fa823100ca1eca473d1fb07da489caa888e72796553c9b588ab2a9229023dcc0650822104c0699089246247f404d85b7038248aa3d9c09b007a10fc06187b90f6e4ecc3d98867078602b4241856104d248aa861c54d029d237e46f81a2a10b4ecc03383a7221e421406c809b21861e3286ac43d2811434e9bf84829483434c2088a40a1a748942069216a19310ac22a50c587160d22861c8db0072443a85ec52f0ed542e646594eaa0f3163c33d85e49483105c90a48b3aa9e1a0490c456987b619d4a4d4473a81a50fa1e0c52d08a9048e917812308e615a403988d3078242f4864806b11660264017804b008a011c863906b217210fc52090cd0b96430ca4390c521a61fe42ce849f21aa0f1ca558890948301aca5048b383aa43121e0d22f024611cc2b4807311a622cc0ec8099005e012c02285cb036208ac520804720f2430ca4383c10e8a185c888c65b0d1d0f06031822b245e481c8419109221a484404d849f018652e41e050c38b96076490b920b0ff252148899239246e12bc24f8d80a0f3018c90a90872222482404d9539290a030c91487b9093e16749d983c69483460c8c0907900ce026c21f88f3aab6030a459c56900e6234c2398123245e22cc03188f3013200bc0258045008e290486090c3222e49042da868107b62154a06886b1156121c2a684e30e4a1d0c2f285910b26487a88bd217246216d41ed88532766236c84450c3a41a420ca509206a18347fc8fc94a1210129060319227242a421c88883a511b6026c06c88470f12044c52048f3a45e048c23985691166018c03988d3036e075490491f701a6482c90685b50d0255341ed8725222d236e01e952a916701cc46988b30132012c0229566916707548bf47bd87420cb417745699166430c2b495632192048c85e8473245e034c83588db2a520b043de48db886610fca6e90c6916715a42398123245e22cc46d90c122f6478c47980d320fe026c03383a70216044c52083d910a6) (ReplayFast.packedGroup 6 0xd0c112964b026a04dc7328f09242a00b40ad85771dd208240dc89052ca63d94b2a8f7f0b8639940ad8ee90412241401d85772cb20f3c1f69421012e38bab2cc5130a02116ab2ac5130a02595422d83ceacab103420581e6aca70cc41a1822502b63ba473282090a2614041da845d2c9a253a90ac33106860894b258e650a2614041d6845d1eca4854b298ee8a42b3c241d78f7f0b860eb47b2803d0aea06240db92151f72077c71783f3284148560db8f09075e3dfc03685c3075a3d941f88593242a170c45891f91f2d592e28981350a0204dc0ae802d075a0ebc2ba845d2c9639947b28f7f007a59547748189036e07440e98e2f1f720ffcb2bc5b5284159561d68f652ca708244a9964d887e3e5a483c3ad1eca1684104803d075e3dfc48381d91c5e0fccb265651875e3dfc1d68f6507e2071c447894d120e1fb404b87ad1c5e593e030808cac97140428983ad08ba59242808513075a117410589532c96394c21e8e5aac970eb4b25564d80c2538ab24c575075a592410689532c9711142208f58ac93391c0c481cf1ca1591e7338e650b1e0cc41a182251c9a04d419c81371c92094411989390416391c0ad93d7005a394c1d78e5700da0fc445a4939826a04dc49c8937005959161058e46ac8704dc09a93d71ca601240298e091c820ffc16c849f1cd616ac72881cf2c7d59060898144a8ef175c0409476ac7f0abc0c3563d815604fa0bfc60b03ce056c016817f0b1558ee1b782c9072a58e6413883e8c3f1d7c30f8514ac6f057c0ae824eac6b147cab65633875a0ec422a56318d8e1b3c2c5562f8a6e555c9f58552ac5b1b84355872aac5714d429b8d5eac5315ec2b786d6aaaf0decaab5627a75e154ab12c50b0a0a133218ec14904374f142a9421584360c7410a551ba6ba4d841c095ed029218f405e8474a5e3151ca8d8474a09b4bc482683f32619588e1fe83fb20c1588697b904108024c0ab0fc1a504a5587606483e908dd56ae3a995aaac371234252418d8b56063221ac4f3086a128ab0cc66904a5095e38085490f05094e12b833704a5585e065865b04a95856380946eac271c04a7f561180f60faa446c51b27822232b07c1a505e9583632c88eaab5756ac3b3560b834a5826a938250ac0f210c27b56058a8a23ae1c687848ec71b9c66d429b8d6a0d74317876311d223ac40e88050535580e2ea81aeac03147442255ff892e03a2afec3e90db557ee1b293b4abf301e40d655f78156085aafac1ef032208faaf9d4e508dd57c6a7d88d305e15726ae488e8abdf190caf6c3810a7e1de2af5c277059157a62ef82692561579e2a493f6abcb0d540b2829eabc714ac31795d70ecd561e0759586a93f15eca4f55e18a4e1d9a9e6c7550dce09dc41b8776834f069c0d4831282971dec9af814a900302f49e64213905a200410955df8a964fdaaeec07d0359576e3818782abb31ffc41282c8901b1f84406423d832208f214dc26902ca084c193829a8eeb190c3ba55d783de238c4758807100a1e7c11f8213037a1a12aabc5372aad57560f7825f042d574e293888caba30c9c101829aab471af4ad155cf8cb6032c23855cd8d961dc2ae5c63d0ef1572643c84a4ab8f10c406280a0ab8b06a4a2f558f8a76563aae1c3750eed57064779564ab7f0d6435e876491e3123437284a511e21ddaadec36b276956ee1b5959cab6702ccad955b983ea032c334838d04a956de0ba82b4ab6b190c3bc55b3815e00b2ad8c17503c556be14182b8ab5b141422d55ab906623b23fec7fd0ec91e8e14e87a310f5556629f9558ab530e4cad3d3790ecd20e61b5852f0ee1111e41c8446ab4b177c39755a386b24e6c3b255a1859a567e41387dcab3b14bc9da559b8ba206baaccd35d0ef1565e16e84cca49706ec92555958fae21eaac9c84311b956469b28764ab1f1b943bb558b8bbe562aac6c175056d562e131927cab130f9c2c555878d4e0ae2165c1910595561607582baab0701e40165581901620a2abfc1db222d55f605b8224aaf7032ca2653c780fe4f1aabcc2310591519e317888b28ce084a409c2770322204c405823eaaef0e043bb956fa6be0522ab6c0f302794e6e9cd829caad70cf41105569866e0882ab3c5230d661d92ab2c6b326e1558e62a83b7187555863ce88f6aabb21e4250555b8dea1ddaaacc37b2aaf1b9c3bb5555852620b2aa9c27710595546149821882830d5429080ab01f60502aa6c5cb035d552e394879d11d104a6a9e8128907320e447655418b56061aa9fc79d0e6154f63e787c2aa734e8414f553580a60612a99c1090dba0bcaa98c1a5049d54b62d38186aa5716848f555298b4e54660248188aa17104cab1550781c24f5aa7ac5c3033d539e36b86d10506542aa71d42d23d5537e1568100a99f1c942f6456380f2158aa62c5450f05434624f90d0836701e40d954b9852205c2114c7ef045152ae2d39416a4631fdc1f69230a9431f9c0b8521f80a6487a114c22902e1526e02780d4a933074c0c554778b5a015c770545980fa0b6ca6042b380a616ac159818aa85f01441e6542988125382a04c40907994fee2d483d2a7c716548f553cb8cb606c29ddc81104dd4e762da83f9006a1654914508b8b2a16c433b908b23d548fe018805b011948f60e793b0a473130420488d2a46f16b402b94e0a46b22c4918c7ad0119)))) (q (q (ReplayFast.packedGroup 6 0x22fc1378e0f1176241c4078ed6920f161445f826f1176241c7078331068608940bf89390ce63934017896515ca4f247068e2b83ae3b6a18ec539063938360178e0f03d63b9416d8eb700ba383404683ff024e3b7c02a8e8c9c1b163c339861b0f5222e431d8441245d2b962d785d70b963b8c77280610b1e0fe4914496595ca2bba45dce0f036e594c0e581b10b963b92137c8bf0b0a09bc0db9653038a071c0d885cb1c5509be2cd8907117e0cc41a1822502fe161449c86730c3639340b787e9117618ec2208e23120e0cc41a1822502fe161449c861b1c9a19cc2cd816f0fd222ec31d844110221fb413782331e02596c0a98e4d02fe00bc1988343044a144c28480551d3e11ac2eb81b11c1a02944b283ed0816422c7c9496592ca2f0407680870f29383634681d71e81241e45f8331068608940bf8585127219cc726802f1c8e38242cd81c528161f949b589071c1a392402f92209c1b19cc723859b005e0714a0587ef115a383473081d71ca138362d885e907fe0fe47298e571cba015491c8e41024e3912483c331068608944838aef15ca392245fc331068608940bf85851272393445f8e471c1a06dc0e381b91cc216ec7244e0d8b36012c339861b005e38cca0548bf8a02144c0bf804b08ba0cc41a182250b0a24e4339861b1c9a22fc706859b02de38ce3f488bb2cb618ea706c04b1dbe11140498aea917f012c33981b7117e3b7c2228b73179a08cc5728ed6917f06dc02581c7037222fc2228f610b763bea45fc1b90b3606dc02386730c3600bc31d8bcd117e1e64572817301e63a3a49cce4d0a2614047338eeb1c1a39d4719804b08ba3da42228aeb038e06e449c4e759c1a399c2898501038a39d4755805508ba3da4753c44515d538362cd8e67036e05bc3f6884d1c1a012c02a8e331d5639d628981350a12049c7d78ecd08d638fe260811e9c1b399c0178f69088a0f0c1e38e0d1c66011c07a8eaa9c1b0ff47cd458582fe0cc41a182250a2604d4280813727ae0124029845d0b0a3da47338e331d5611141068e0d02f6384e0798b869c1b2bac0df81cb12733c347de85bb8b9606c22c2c5010a2604dc09a93d708ba05fc024802f06620d0c112861b0ce616ec49c8e090b0a39240d885af0b9639840e596428b0b06fc2c249398ce6083449c84450b3222945b98bcd117a08cc42683c315ca384c1fe8f0095cb06c44a7c5cb0d1924e61068e1d120e3bec0d885d70b963d547b0806107f2163c0e5922b1eb1241e11981bf15c916ee3398053009204dc09a93d7005e06dc0bd85bb041a241c70e89391df6203e11985bd00be09bc407819e927304dc09a93d7039e3cea483c20d088a16644528b73170e22f4119884d07860f1c07d8e8f1c1a074c1ff8ea68b7706dc339861b009238242c28e4903a639842d896428b0b08cc2de805f29de067a0bfc3310686089428981350672140409b817f120e056c0b193d72cbe1614016845d075e24e42dd820d2c92399c7298e571c92591c1288673046639844d081df0c1638241f9898a8b770ebc280851308ba0d0c19c8e651f923d947bf85bb04a23c2411980ab132116ee2dd803d036e07440e98e2f1f720fcc030808d0cee5404aa4493986620d0c1128907026e04d4280851327ae11744a7893906620d0c11285010a2604dc09a890727ae11744a7815b005a16140b1817f067259241288f1b1ce9241e0bf83310686089409a8339026e38fcb2c8e4d129e241c128815d005a0eb4b2d83ad12733994b268f64920f39344a78135026e24e473a8f1b1f923ba4119803b1e120574016857d2ca206c47dc81b7120d3c6e49c894f0a2604d4284813708823e6c2358233075e55d47804e75927204d409b8e651cce08cc724815d005a0eb4b2d4e4d9c9a59147324e4d841208347744e3f86620d0c11285130a023cb471f8e4c82ff0cc41a182250a2614040bf8f2d1c9a161471fc45b1db2083c4a784411e4516167268f2d06620d0c1128513026a140409b815b27ae597c016845d1e3606dc1d784450b3200f478f8585146e0f0c04b884f1c2e1ebcb27458587e20fcc79481df1c2d05fe1988343044a144c09a83390a0204dcb25921502fe093c2c2945702b64f5cb2f802d08ba0ebc73a8e491c7e394c72b8065288a0fc41f98e6103be382273ac20d1cea24e2a2bc33906620d0c112964b02fe093c90a8513026a140409b9655041a515c49c802d075a117473ac94f088a3bec1188e74acab392471f8e470462082c49c5457a42a08341988343044a48540bf964b0b0a24142bb85130a12140422d846d129e5954b2d4585ac96144c280945708b61612b2fc135026e597aa2bc1b728ad05fe90a833106860894b2585130a02116c0bf81b70b0a515e72481b90382391c8608e608b0b04d409b820d129e596c22093d71e020f3e0dc922e82ff11a409a813702fe08344a7965b08820eb49eb8f011eee00b491785c300da15dc0b783cf0fca0fb4a2b417f826a04dc72d867f2cc6391c105894f2cb60eb401685890aee15fc2c2890512c60f3c04b817eacc711a472b8e5b026a04dc0ad93d7005a394cb2d83ef123a299c51b9661812e182c210565f8312056c2ba802cacbb0dcc1ca494f826a04dc4a789530059596eb2d8441087a394ab2dce5b088a3d62b29d6530372071470956539dae06fc70752158662) (ReplayFast.packedGroup 6 0x198c37f877e9ec304fc3eb88ef0ecd3d7632e858a9eab1e940a44f49871a19643c042e98dfe0ba2168c36f07210b3e1688321059d117e02f845e8cdf163c3374f3b8b8e1ce430a4edb826a04dc76d4f2d897e1c72794c5b30e4e17aa78fc29702e13c6e26c874c9e2301b42b44f0da7663b5a784c49f052e2c12407c07f101d067ea8f819e9e03262c3348a569df7004402280089def172c0eb920c9dd7010c2d0940a921704d409b8909121600b2774c0cf08d93b9606780089dc7032c1274edf81e604e276dc15b009e00b276cc201017538760188e1c9daf164c1e14ecda7821d9a765c2ff0241385eb298ef11db206ec70b4ec38e76536a75bc0ff0579392609a81371c913aae0698008808f011c07f419da86a0672754d36d28153a9e09a813702ba02040164e9b8b42010c74bd42d28153a3e29f81489d1b4dfc1e14e818ba60faa73ac58f038617a2735c52b06be1d9a733d3630729399604091fa9cc320f41c84e5b87ea54da72bc53f2ab24d7c9ff4e53846653cc9104e51817a035221cc4391069393633b8a4a9c8f010c2d08e472a5539262ba85770059391e9d483c2911f223c722d3bb0fd139061d7846a9c7f1c241794e33826a04dc1d6804b005938be32d82509c57106c30a4e1d837e52da704c0cb01a905b63f3816c920f0ff470489069c27074c308422984521ea2707c53f2aed38360938ec29c134ea490d4939a80e02b2483c1c52a5522ee030939c911f071c9f1480f826a38fa289c181043d09be46d884b10d610fc1fd8482830f0174046417f8fee215c1ef402f882a1d1430a40099e6e00241988343044a05fc1378f65005e38bc02480471d523934280851308ba39947cb843f12c900be0048331068608940bf826f1eca399401780170032223c7748053030e3ee40e583ff101e22ec7bf84691f9219dc2d881231f2d22ee1ff81cb2cad203e0048331068608940bf826f1eca006400b802f1cca223c7748053030e3ee41ff81cb1d0248fc3d493b311b63e5a0c3cf65111e3ba40c3880f1175061e2d3851306860ce40db81bf030e3c247a485cb0362241ca60858b05fe188c0d994be91773d944478ee90b4e3aa445d87a90f4e4ecca0690d11f9a24e47bf943f1e12074cb1f8f489273169c2e48fab0e7e103c30a81dd1e9122ee093808d1f563b2c030947d1efd223e0e2952b0fda2134407921b1f2d203e1fe8f9684df39940178057009601547268ee91c5e3aa40e2826f101e3eac0938ecb11763ee444787e526d604d4a3d811f1e920b0426082db1efe52c478448bb805e049c765947d1efe018404683f71f2d203e0e287a90fde502c2c685130a02116c1e5426f809638bc02b8ee9038a00bc13787a90fde4f8c7dc84151f5509be1f6808d00c23eac2048f7e801305fc1988343044a09bc004880f1272140402580470a26117445d820d1c1211145e480f51d4138260258f5c9273203c0048e26901f0cc41a1822502fe09bc004880f1c7515861f68560901f22ec289850100961174704880f0096011c74b820d2cb6024c57581c7012a24e47b04e098a02144c025845d008e0124106844512ca3a3474f867f179a024c57581b91d1e17449e5496581ea2f2249cc049008e25942e28939290d2596198833f057a384a49cc04700920cc419f81e1056a384a45dc02f1c12012c02480471ca6393472389391cc2171445d8e5d0836521c0f08e50917739047238e5306620cfc45d4939838e223c3f6884d21aa396a2b0d0d30785002600485611cae020c4b2826e8ac30024137817f005e15840bd8e610b8a24e470683f71cb538360178061011a1ea49d987ef1c1e391c2cd8e0c9c1f00bc09a813727ae394c2cc965b078524e6730817f002e00641988343044a0ce40db81bf038a392472389391ca206c4a6085a7030e160417f94be8ac300bc0bd8e611cb60fdc2b081b7037e06cc724456180c20234a1087a90ac2170c3f78e490366074c706ce4d2816391a0bdc0610cfa163c0e583f90b6a48a2004c08304de05ec00484411eee259623480d4801305ec289850108b60024041826f02fe0cc41a1822501aa259410680831c1e2ee470684690841383e20084691ef5383602a8bc908d203d474d417b8a26140422d8009041a05fc1988343044a05ec706867f0d262f32706c06107aa020c09a81371f2619f40e5939d07f248bc5dc93d7084105ee03084412cb63e4c02b867d03964e74917400984de05fc0bd81c50b3647ac3f487b5041a00bc70680ad0012538c04180d508d23e8c1fb8f889c1b07142cd802f0882596c70683ed0816538c0308f769c1b10cc9f3496588d23dda0bdc20d02fe0cc41a182250a2604d4280813712ca3bb49eb805302f6077422e8e0d170e03cc7494e0d888a3cea572c3c3285602324b2c9651dda08340bf83310686089428981350a0204dc9eb80530b4e1174572963f1c1a06fc77d8e8f1e22111424f8bc89c1b596c5754ae5841a3bdc79d81bf1d4d25964b281d31c5525964b2826e8f7311143dc49658366020c06a4907867e143ca5e890692730cfc2878e471cc239442d385cb297a24e245ec8bd109a0f0a49cc58b120f58fc352426f86860ce413788bf8196095245dce6b057a127c14b8b88901f203c02b804b1c1d203e70e80491dbd161616d947a84df05fc1988343044a161472689390ce6)) (q (ReplayFast.packedGroup 6 0x5cd60f281eb00e64f22b99c379182d5cc607180feae5f563c47d87e11f715cb69ae923eae5759d410b572986ea0e5ab93d02717a95c9638182f2ae471d543a98e02ae430e5c9c39026ae3f4de49b8571d8a4a5c7290ec43d24395c7607a84aaae371f1409555c181ea5702b8cc37706fe3482b8bd1ff2bbd5c563d088faae270e1c1d057118c121a4a108d67504215b963eb96e4ae1b0e1cb3f5703a70e0e52a9ec6eb2497123429e8fcca3ff1974b8151e3aa7a04ca813c5252e19401680291ff2496409a802d005038607248f1570f8a4a0d44b86c0f502795c2e0378073049d55a6ab483a0ae131d641b395870442140415787708eeb0ddc3ba500fa056493c0dd9204a00b40140de900eae0f03d4b0d5705803200ac07f57038cc658c2b80c3672dff1b3c3b656fd8b961842b48c6dd02125a42b7dc1cb037e495ab7cc63d2bd91c4e38987dcadef0d7c9bd43e387c611bab7acc6d182e395c63456f3892a1bec3629654ac9b59342c55473870214fca3995ecade341840e3900caddf34743728d10addb0fc482156bf87025afab75d01b2056070483056e989ca4aa2b73d3612d713d861af852b1ec159deb3b8f64adcb23bc3b456e380e20472b70c3e12d5b151c23556a9ad5a406aa23d4472d515b7e0c88d1aadbb03fc15a56db8c22505c2e38780adb3171c38d55c186be4dec3eb95c0ad3b18f4b4e56d78fc223ec91f4f5d8a961bfc7ae8784adab14f41c0921b022e51ca094c35f02524deab69c8230f995b4647687a124555b3e141870305e15b362e6949f0e355b2e36e877aad9323ec3f096b8ad7f07d41279399017a18f4b5f8e8e9eef060c7bb56c7ab36580c3c056c584aa093c2e896c380e653029afd35f29b95b060f581e5289f01cca27448780e6121ab5fd35f2bd95af668d8cef0bba3472b5dc11105995abeacd96aead7314fc9ff56b78a4e11043b356b580fa4bc2b59d49509955ac6b0193bd035a01f426756afa77a57e423756ada01a06f483056ab86de0e52b54c1150dea0b3a142c28501c20ad23b2c3530ec95a9e38a8786ad2b18f4b4a47758dce1dd2b52c54711a55a8e36e96a18c7a1dea9f4c1750445199633293e8ad3f1c0c0928770ad3b1b743c3569b885e1974311569987c2107ab3fc6572cfd5a5e2a594d0ad2b02f4a6848fdaaea23f2b49c3e108dd5a46a39923eaa6748fca998146ad1f1824345568d86e6544ab45c1612c9559160fa838d0cb23d24b2285d527312006af688011d1d56b627c95acad130cd415a56878ebe07e41a4568586ce060c36682b6ad0718f405e88c0ad0318f4346565f8e06597ab3fc54b0f0959f60f68220acf709d4416537d826a0a149be56798a560d7c09e9677a72e4dc2b3ac8050fa559ce36882b6ace348e43ed566f80fa06c2b36c6d1057159ae40387ccacd34d8c0a156678d4e1caaadfc3732b7e3ee2b32c3731cce3ee2b31c1912489597e2a58782a2270cf419783432225596619e832f056d595e0898d10acab0a1c3525653856e0ae40298188aca325744b0858a95771f244204ab7956e2aec2c5564f8c5e2f2ab26c42f0c45592e142802cac931b343a447138f8a04c2386c7130e195916128964504a9444e9c891130691591e02790c0ac8b01e4a605643a70e0e62b20d59f059d58fe11382bcac7b0d249c881f90b1539061d88e40ab0f0d9cac348a780fa229aaf0c1830445574673393feab7f4d8c1c855b5864e08faac6c1810445561e11082a185420d22ac1c6c1119e21caabbc6650b151c36386858aaaeb210c1ca556d86e60522ab5d22b1969556e32c868aaa9f045c29e8146aa6f142c22a55318c5a57820bec17d03d5089e19e82268dfb1bf4383858aaa571934329858aaa53058c0f5551f82ea07aaa7ac54708e153ce0fa8220a9df193c32a858aa8cf0d7ca3353ed8eaa4fb2788c5431f7939d61fa8f1089d716dc73a443589d610d2a71c3552ba115a61fa8568a3f316d48fc520983a64822091c3fb02451fd61fd87f4a9bb0dfcada466f8b6219ba794c5911e513c7e2cf8f1e920f00d448354db8a7a5902017c5a5005d52fe1ab956c91770d9cac64757839222ea2f7c0650bdd18763ab861c905f0eac41748178756205a249c3ab0925221e3ab88868f7f05643df479382b21e4a140c15905011e2e0ab878a83e7055c0f954b786b64eea91fc53f247d486e1bd921aa933150ca68545f8a86422a7c9c3691f253d961af8f648dff152c37f54578a5a548290ec0432439511603694f4a86b148cadf50d180824342a14c055285150b62d39498a8430704aa7489180d62242753c3af1d4d239e02b88e6a80f0d94ace53f583be54a29f1c41929b9234e04088d2a7970e049b0935d0a7e48fc0a386dd021213329e0c51b08f615529ddc5292c794ea62948395270e58f29cec51f06ae154c9d79634a47f0e043bb523986be14ac3e79365027a561c9b8522b8a4603d41af813ca4530694a2f521b8a76556a90ac54507161e0a906c5370aa547ee29a88c29cbb397c72e8514a11714b42af4fcda7ea051a7e4c337065608827dec47109fa157a7dcc53d0226051a7d7c5390eaa15549f688930c7a4d84a2680bd02913eae2a98f9ba7d61dda7cbc3892a613e4e365876c9eff0cf4196817504413dee1288255013e560a7bbc3672ad60ada7b4c3532acd3d96295813e8dff) (q (ReplayFast.packedGroup 6 0x602ac1fd873307e347cc188c6ab0e714fc5bb8b9d30e35b24a6e57859992346cbc287db0f9e5ea46e958318c8614fc13b837b0eaa097cc1281ef11ea1f6cc18586fa6f64e5c445586d8d5a0e0c196834b065e0d941b198511dc706947715851b0ca61446678ccd171a301429f852b0c5e5374c35d3930ecd6146c32928330ce61445f6953330d34f3cbd1585184be31b4a999850b0cf31ac12f8beab0cb37f466498012a661f32c31c52b2f1a222ac18c8090ef660c411f472184ee6092009c013002a07fc3905861999605945f442d383ea0d24169824eb0836104576585f980a305cc298c5cab3f09dcacf8bdcacaf0444b2b581f8b561b4ac0bd81f302e3332c0fc6b5303d61762d586d8adbf319cb6f8b58b0b7137c95446a18cf64a82172c2e50d4144fe88e913f037a4432c2cc1610052007c08f82f8b0af1b243b65855aa821daac24c38706ca6124b6d46a181ca1a84147585384ee567e1bc959eaac35584397585191c6222ac27c1c3249d613618b9282b097505cc24c5a30ed9611e0888b14aeb70decbad584587125ef2c21cb5902ca2f9ac20cb5916ba60fe31792e2b07b5ed45f5583baa821db2b8dc37b0a7e0444b8d8146b0731c2408f583786ca5f461c197d0b06b09dcbc858338476493aaaccd1f2ab237fac18c2c7028d4e6e9cd8768b05f08b4164582d876e353234fc5d30d3d60aeb5c86e70fba60a641396bab04f0de41c08d20b04b07bc1aa87fead7709dcb5d476986b21da2ad0ccc91a3637e4bc2827707021b9c08895a0ae5f0e04b975691871206941c0853f24525a44178580fb01e333abb9d64f1b762fac3188dfaac9f5dcc316964eaee75dcc5f3582386d64fcabc8c3572f225ea2c10c8250f9e52faaa9c3772aa5607e3598cb4afbb03cc1ab9819053213b4bee581da74252fac0dc277049560661ab80f32f375e6ca5f58178d72375ac0ac54b0b161c343318786b0270e1cbf546a38d46125c14757bb870a0d8cbdd5811a8f65152bbbc3812eed5e1e14582f0a84f13e4a13576b86ea5daa24cc4990d4951261bd975b0dea0454a24563b84ee58eab77d7872ddd603e6658e57190160369b0935d100160061ab98011bf53b7e1ab8edeb0170d5cc008d1eaff35fe468e575b8a765d6ac04c3e10845601ebd4939728696016b8194beb007056c0ae81e4afa30c0c1d057bf864e09d4be8579181f65e420bbc1770172088abc7ce032f1e5efac00c0f326f55ffebd497ab1bad5ff647187cd06ae4dec14a9370af430d5cbd0937aaf9b03ccbe657fbaf5e31aabfcd7b51a3d5f361ab8e032f9a4e849bd57f786ea0e52bfac11302595fce17496a78a625a9abf8c60b0d255fbe29e8deaafdb208c41682c903da063c12757eb861a0e82b53c6c90ed51ade1c596a68d5b0e0c18083a08adb1ab435b856cafd303ec35c829cafcf17242c557e58a625482bf1c32d05e54eeeaea967527755f8634d96290e355f7e13b824b27755f7640e8814afb75c6460b837b18d95f6631893f3195509660d28258afab0e240d283012faa1f8447d923f2bda1b7431e9608afab0c041c0853f1d1e051c05e81092faa3e5a9acc3830e064d62bebc37910464d841648143031e02f412757d5867a48a2b2fc38b2cbd5d06ba087d0afa7080c41657d185e2063c11f57cf97d25ed6bda97aa8f931f2440f57cd9a42380413b86b52f9703cc14e57c986e60e42be3c28906915f1611097c3809e5f062d3818aaf7f333c9c58e00af7b4d849ae9533067a2002bddc1f5272a23d43ed8800864714acbd68df8848b03cc0944241848a0c8c12057b98b4e088abdbc6710ecd5ed63eb88ef27155ece353874aaf635ea45ea57af8a5631a4bd6d78d27155eae29594beac7358e41c857a986ae149407d813cab4714ac07d95a2af4f20f4b5553958f9e4e52400c38110015e96317927eaf471f34a5f57a18fa2207414c81630441553e1bc954ea72b4e547b2579f8f9e04f2bcec1c925bd33b602b8cecaf371f4440e8298ab3f045c29e82cd2b3e051abccc81d0fb95e5e0f6882caf2b08e44165793870a0e82bc8d3a105395e3e295978d91da1e84a5f56e58a560d7cb728f64a31b0894110804f23195e2e027804d05695e26bc38e010dd637aabc3c6e70dea379abc2d6b91bf95e0eb96883aaaef197cabb57818c1607aabbfd4052ebd5df61b480192c625dee15c8053056d5de629f8381028d3a3e1c08e8e95772aec0985777872a4d8cb5c57758cb65342bb9c6391b6d5dc6215866908e156163539584889b0ed4226576f87c25ace2a396b2aedb18f405e8252abe757cc129576b91fa1de2bb4c15f02ba0942342c79f0d095d9e2a48786aecb49fc8fb820f21215d8eacf82c8aadf57b41c0853f2add5d862c485770da15d7e15a973b03115d765ce8bed1cae2fa2badc6f50ef55d66b8a8778aeaf1984333858aaeab4d74b7c875506f24d849ae8e8f2ea602f441681ed04a95d46ba8807d049d5d4e1bd853f247e0b140a3575184aa093cba7c5d129815d361b495cca6ff4dfc23f574b8d522282ba4c4970a295d1e8549745869e0e5aba1c7dd2e831f14096558988e211bc217958894c7298c532802c81bf09f406f573f91c61d9ab9ecc6d2d72305aa99c53f07024d849ae9532abb70e2caed573b856a16ac15c57398dba134ab9bc5270c5a1da2b8dd71b0fb9) (ReplayFast.packedGroup 6 0xc8c0f788131a3d1cb65768aff30622c52169cdfd16b25c6c68d41cd846e0e0c0e68cc9199e2c1c396875906ca60dcb5e83a11996177c76f8c0505a62e3413497d925691cb66648ccd0a7e08dc583872d06c65eecbe88c051996190c13194dd0bbe4adc47a92b129565cca396cccd19922e3444588ed0f4255aa191c64306b6578a149c8e728d211620e6c1cd0526608c1c18365074260dc3ac8323046e4464b5e82d3279e38046de8c6d01e6177c294837d04c652fc3e687d126c21f1443c879d1f7237ac2a38dd902021ae4896872d025a1294a4981090dba122c26953cf870607343ac836507420a4c11b8323306e608c88c96bd05a64f3c2ef8edf2a7d0b4e06582d2ad7b1404afd553fb0460e0c1b28c47070214fcb97852918ba52fcc0787cd26c24d7474781470ef21ddc05e81090c7a1b7411092f1067a399417c53cf839a60dc1b28293304636e41c08529297e603c3e693611f723a3c6f380bd0a8e08840fc81f52fad44665af8b3d070214fc29494bf0f9a4d849ae8e8f29ba1de405e8aff0c7a4f0a149c237039a0d94c1d983706460d5c14989270bbe44645ea97270d7254fc3e8511982ca09a49024edf8c86098c95b984b2561249ec1b8be930c203cc13497b0852760ec5af8aed16b60e0429f80f32f420a4c0809118852703cc3aa83570406082409c87cd0fa24d74416879d0ef20a4c33b8730839b0c8c11b81cd06c64f3c11b8323039a0d8c1a5832d07060c0cc28892716be2fb470182692f49249ea9c928304d25ef4c3447fbaa6a449a0e6c323070608dcbe897ad124e5e3cb5e81632ff25fec06597bb03ea5afc6ff980d031e177c3e687fb039a3b7c04180a301a95fe629f94dd11ea1f3cbff56bd8a7e5af4bfd81f5043e603405187cd1dbd5af6a6e88f50f9e5af476f492784022d7c493892316ba1e44bdd8afeaf5b5f441918237279f54e4bfc97ad04d24f3abd6d205256a239ca3484592ee54f3e5f593cf2f5a2fa2bfcc165307a6182a9cc35715da2d74079986e864737f41c0832306ca54e4c118db70a5252fc3e693611f723a3c6f280bd301e08840fa97f8b01f058cbe657f98a8e0d94c1b822103f25f5e1b2876d2bf613f423896290cd554e6c1b8df901e60d5c11b98431ba61ae4a9c97a8af9f06ac3338252af9b0d9407983570eda57ec3538517303a0a7abd8c10122150c8ebd88dfb065a5f4419157b1870661946fd830306455c6e13b80f32f32567c0dd971aaf3309dc1ab80f32d725e6414c559f87020444c0547918c860d5caf688f511f61f3c9b287e11eca4deca988e8f013603e407780ad01821e429b3d4170b8a4d9a3b4c101221908de11b854b070e1e0c36e93bf0ed23324602837d2b3e32040888cb501ea5e8e09687c10f86208c3e782cd0636409ab99c7cf1eca5af60518222ab3f500c3568cbf06ca0d8c7dc8ccd171a2366a0087da8ed308dc2a583870f061b749df87692d7a567cbd1836511b20df4b9948d98dba2364bd7c2772d76208cabc48d986ae1b7468e93b501e6145c09e8d070fa21ae446c57a38dba5ebc68f8c6b06ee5aecbd1882b09ce1f849ff57afaf5e0df436e852b2ff25e8ec1096baae7b0e841b1973d04265ebab9ecd1f30ce03cc088973c84275fe410997ceab3f1b741c3830d04ae0afcc09965706c64684c2f825f2b3e2e72b5ed3bf0a96576c35683652ff6500c1be96bd2f2337a4bc2c0f32deb044cb64d7431f715af61be854b2bb6500cad0c52b297e1f343eb936111de3ee49c58de68ed3319c1be87691a3609dcb5d88250f9e206cc0083652f611da6a0186ad1bca0d947dc94b53001084e12f81ef06ae0ddc13b87530a5618bc41682130f9a238c3b4829726f5092e35c9790846f092c180830d046e603aaacd4dd272654c211bc24b06020c34aac8d2104ee609c08883572f9a0d94abc936110464ffc0a182c909e220b40f6823718da0e14beb555984960c0418695a1061a0c04b5e983f0a7e5b24a6e95592dea0d6429583852eaa5e8ab5ec30d06020d5cc1397f906ca5c8c0659785070a5af2bc2d7a91a0d5af668e972f1a2214fc3aa87cd0fa24d849ae980d0f3a051caf6923f03da042431e86dd105a094c97881cf03ae0f84b5e924105261cc2b91c53f182e537447a87cf27e661c2abcc7cd10325ec2125d86d049655e46678c812d7204443ee87c5196a03d4096557986ca0e841c2836d2f0a5c8c6368d2101e609dc088973d04be2fb4c118dbd0a5252fc3e69361104655e40a1573da24e60448d0572386ca0e841c297850a7e5c8cc11973d29ba23d43e7983f30e333ec29494beae7b5cf462387db06ae03cc294979eb07f09dc1b296b90fb61f3c40d97b186ae03cca5f829d0a2e1a9c3b85723b0e65ec4c18973d0fb61f3cb9157b1982e03cc12f97a1820244d2b91d7b130625ea4629424baf0a092c6678ccd19025ae43ed87cf2ad5092ebd0832b06960cbc1b1824b0196095431e97231c063484079827702224decbeb87ccb0175d8cb5c5723abda14fcc0688fb0f9a602a125d7232fb660fc7018c6d1a422fb4079827703de092c9bd57a1ae460e841b683852f42380c6368d2106b203cc13b811126f61f34bfed361104620b40a1823705915e86c1f97a11a3e31ac29f9870af430cdc29f987529ba5cf49b080f32ffa5e82c3ac8f511f61f3cc05c7e127fe))))) (q (q (q (ReplayFast.packedGroup 6 0x20f2bffc37b18195f5e1a897d6a4cb071c0dc92649eef168c7bb57fdaff613d44d757fb870256629e2d3c51129566629b95990aa55fe62609784a18b151c86257f386ea0dc41b78c1eafdb40ec1fd9054afbb033ca9057db86b604fabecc32b05e559b61ad966c8037006c00880baaa4b0574a9257d7ae0604fabe6d0230376491abded251037e40b2bd8d28720460fcc94857af8a0e11b2bd6d3972ba55e961b98fb8a6b748e47b2833d26b550461b9941088eb151c23a57a191a611babc8c5070a2211c2bc7c54709955e1603f83ea9f9b3f342aa573d8bae162a4afc95f079959362c581f92c995ca62b783eaae4f0d6c09e572386d21dc27cdcf9b0aa95666acc8892adf70cd419582b6adbf155c3b78398ad7f06e40e29014abc7056caf156bd91521082808d0111e3159ce283851108d559b61af8bb4acb70ffc97753a986b64ea2808ce1b03963d1a40cd0111031592e02894e0ac7b0d4409f55f5a0964714093915aabc7057c1104c438a36146462155d586a65ca2444d23708b11bde44486f6ab97082c10490a6ab4349e40e2902eab3f4eac1e5878f0b520aeaab5c5a30b4e0ada96bc3750fbd49568d892d7058e49524afc05712bd54fe1b496310ee11ff627c87fc9f5714dc7d55011adf654fc0e09010aa7f5bec81955398a6211520dac1b5099146961be8ede8f4b056c8d241458a721e940a254d3af1602eaa55c0b50059086e29c821b02894fe61a893f8a7e30d9cb1e53cf892a1c2c26653c58f9e04fa9ddcd45296e2eca9bdc029023946960ae81e2a2fb1f3ca5b513fa6164c8c1fc904aa233596c7e850c5a9a611aa84ac32b05793f369e281469dbf14e410d814685430a9c1504ebb8eb60a0c862495f86ce014402a963e91af0cf419782bc9033491480e81c324f9204e014801701fd20269b093fe90074e44b258348900315ec2b786d08e5b056c0b0872c8ffb13f423547df86a61ff2396c5890aee59ca394cf6906a64e2238fd3652ba51a1684a820f23f913d61be831c89db14e40a244b785721a6c247449184ba49ea247d73b2cd90b2e2c3857d0e3d0afe9ae936103ea0e24400429baf5252d4aa7428186fa5ff211bd4b7270e5d12109c5870aea1b5a0e6c54b27e24fccbf9819586561e0a0c9c0ab0c624eea009c237039a4efc2a583870f06004c664819503262e320cacb0719923014131838706c60e84a8a81950626500c16f8cbf022646aa0cac3870606095c15f8c812cae06448c94193a77e30141be8b070a964fdc31e835b032632040c883231012200c9b2888b199a0d94bec93b52baa14c40558caa83270e1c3c186dd27ee18f41609403197e14f40f7835b06fa2c1c0898fb91f9a1f7c3ee87e109ea1244247880b0f8a22041948281064604c425b88530326065404583da802707349df8237070e13b4165854b0f061b74009836307420c4c15f82572cae1a14c2f82632355004e0098237039a4efc2a584ed05960e1c189821306ca5cf2109c3870f061b7439483132d8e1cb4109829a8e5b60ecc24810101e644fa109c37d0426347c4098bea8e530c4c58a8aff30820ddc1b297ae802708dc0e693bf0a964fdc32e838709da5b1c16587830eb6095c36e81212cae1a14c2f826300260e7c8d040138dba617c09096570dba1a1413183a11d76464c39d8013234a06140de917c8d0b2c54c298b5089db07342a595db28060b2c11b93bf070e1e0c36e872d06c60e8416f868509da612408080f309be3b7c6348de704c6044c87e44ed9032177c3948c6b09da37a2394c6b50e52235c9b2938a924f0df47dc481998d20df440c472d859608dc0e693bf0a96576c396892706ca500c4af4927846e07349df854b0596576c396940312be60ecc24810101e6137c4938edf8bbe459a4afc95f06fa0a6e5bb8c6b053631a24afd5a12f212066ad08dfe8e5b500c342caff16a213b61be9784859707349df8c67046e152c9fb837d16b20e1c3c186dd0c7a13b468d96df04ee0b2c412882910461f3c405832317ce0d8cabc98008647096c19144ed839a4efc633837d28065e146f242d38d0a23e20e6c2d309da2e346648ccf046e2c1c0e68c81304e14fcb5c87e111f61cb460280cb2b965132396d6b90fbe202c3218263032256d4acf44ed85a633246678237160e073464098270a7e5ae43ef87e1101623ec2768c050196572caf944ed84d2190cafa432383de08fa169c1cd046e0b4c3968b5f1a42609c1918363103209dc08884ed059120660c7819118da1e461c280cb283d13b60798357104a208c3e7957926f6380a191cb5f17da05946908277304e0d5c1918385019603cc08882993032206427697ec8e5b1cb4b8d895f039a0b4c396879106c63b7c0fa980f04413b7e0e6895f05a61cb43c883632e451e46b8d820113e627dc68f87912f76305a4afc72d05a6073411b8edf06ca60ec08080f312be0594134910a9dbf5c6c68f8b9d0c5e09a495a43238646098c1348b768e5b073411b872d06c62c5413b835701e65ae43ed93610f9e55e49bd8b5c8e5b08dc0e682d3162a09dcc1383570eaa1cb4c239539070a032cbf683652af10b4e0e6823705a50c8ebed832316be2fb46368d21102705940f782772fb90c8e39683231026257eb8d8b9c90270594be6432386465c6c60b432386462fac4ad895f0f210c8e32183570eaa) (ReplayFast.packedGroup 6 0x23475c803324023a422f5c75d0eb2541a04fc0a1013e38f222fc5d3097e1c6204fd791013e117c1fc805f2831117e04f936b11561fdc3d697910b6e3d4c0db875d0eb217ac22f85ad0bda3d342d683ad02b61aac2c88fb288bf3a1422f47758b260ffca5d45eb813e4dac45597910b6e3d4c0db815b045a17ac1d685ad1e9a1aac2c785911f9d1aae35584010bd21a049b646ab8ebe14441a3850709fe3c947bc8f9f0d3e173c7d08f9d0e4e19dc2f345eb9ea608b404f936b11561fdc3d69791036e117e746845f08020ffc7ad445f8b6e17a422f8f1d0d023d6a22fc05f006e023204fc05f2f2206dc04f840107f23c94a1092211f3a3de42348e7a845b1d743ac82af0e86607a04fcf531d0a06dc7a99791013e39a411688b10f5a117c02f81b71ea65e4404f8e6911564884a108f6b1cee11a42398f5688bf00dcc3e422d9d1a06dc02f92210b6e543416097e70bd217ac34087251f3e3ca43ba8037074a117c132822d036e017c91085b72a1a0554c3e87a90f5a4ecc76b86ab29751dd63ae875b1ede23247b546ab8eb21d6c35c86b30d562214214888711ea1dd46b8830719b139a62db805f2a1a0b043ae875b1e3a164c7428f331d0e17ac79487251e6a3c9c38d8f2d1cd23c82743c03724693a163ae8759055e617204fc09f1e7139a62c88f291e6a173479885691e4917b615786d8813f017cbc885b71ea607740db92211d0e3e74340809f055e0ab47ea8ead0b2200cc2ecc5e92a0261f204fc05f2442508474285ad075a16dca8682c10ebe14441a3850709fe1d6c0ad85d91fae1a7c7c185ed287a39a47e584eb1156503445e81151d9e01dc04f45ed8f4e1eb4a0688b1117a17b425687250e39176602f922128423a147a6875d0eb21b74a4685d91d9e01ec04f8e69287a1eb44588f290bda3f54392981e813f017c04f8fcb27ae13ac07088b11d5a1eb4a814e87af2250847a681b70b6e017ca868f530b9a3a74a4b8e871d625f9c7948ec10eba1d647cc8fcf0d02533cc0f4ec1855e3f3a758d791036e3d4c02f949d1d393a1e02f82c11d0e3e84340808d00663ac49a884eb1156503445e84ad022a4f647684e9d9e9a17342e794210eba1d6473c8f871ef252343408ec11d3a1eb44588f290bda3e143929507855e607a74ec07700be50f40468e590066027ca838e9cafcf19f427557919ea607747e3552f87fa3e52729c6731ca54f6603b93d89e8b1d743ad87190e3612b41608f449e8f1b947f049e5949e1b9c4f24f45aa5e22f277cc75f0eba0ebcbf34e73875e1a7a3ddc4bf0e45076e91b8e1e8143076c3dd8e7301423d141f68851246e3cfc1f88f3c814339cc3dd83ed014248dc7a340a19df21eec1f685070a1a01d405084cd2a8e0344bc840a19df239cc3dd81db03a206dc03a83af00920d1428883410a1a056c06980d1014200b4074989b313a3dbc77e8f1d1caa39dc2d991ecb13b0fec7a1589b8b5a50a277cc7bb07da076c0e8833b06823be4a7d82f13132076c7a24ef99ce61eec77c8f479e8e0fd41fd8f569e8f3de41f88f5a9df30fb491b4e7383be076c7a347bb83b6077c7a380d103a2076c3dd8f1926d63be4a108e72b133130409047bb83b61eec78c536d8cea3c842e78f308f7722ac0ed81d103be06dc3dd8f469e9b1d7c3ae815b075a16b42c547bb8ebe14441a3850709fe056c3dd83af1ea216b434f8f4c9ea33be479e85b71ea255223ddc7bb26da3cfc79e859323f23d0ac4bc5b50b6e3bfa9b6c75f0eba056c1d685ad0b1617347a64f518d023d0a7a6cf451ea252447948f4e8f773cfc7a687bb1df13a362c985911ed9122621e85991d1a12222f7c5c3037217bc9b68eeaa6ff487421e937eb12b0d943b858938416502a0cfc065038208c40cf508984164222c48c3092f253b3623d862d1d99623e1f7843d0b320f6c00083c2833f16dc0cf588d86e60d3413b8391050220eac45c0f52e82409a906c3750a3a4832c44c64327d9621e1b19394ab9b0da429795ccb10b03d4b7b9883a75e47eac40c3870f0561fe088974327fd23962d088e4867f01c4a784339867e0ce41775879a63261e497f543d806250f2c3ec05f287b06fc04648bd8b8650f2452c445007a22f4452587b8cfe4aa2c3cc3ef265961de105928282e7010c0b958758a7a611ac39c7cf2ded23f647e95c2b087610c66458718a7215549f5923eb0df05948fb45038a06157ac36c3612df60e8292cd035241e06ec92c5869a06a49fc0e2920eb0cf034c22c4f9b8a6e3e6a472c8e5078d619603981b0aad30d8cab45861816e088ac2fc73b0e724b62579c63115e5614e1b2876cb0a304441bc8edeac7f0d9c0ba963eb09722543e78f653093028c22c5847adee52d40a35841a97e52d47dc574584d65d12906c353241a55d6aba889eab4f0d4c135862f2b4e5d12c1fc36527e560f61a68394906f1d540f7883729b960c629a8552ab9350d435e95c8b0430d5c09e581180f216eac07c37f1f555b3e17f96ce9cb7019c72d47f583821fd2b36c3512cd958d61b598569e3f00fc78f449986ae58d2146c28d09315da61a183310449575e01a922e834301b40d04faf87023ebaad5c2632bad3deebb48f7aaa370d4cad554cb8a7e546a478c53b11e14f361bd93cca2f70fbc8bd45f98bf2532a766c51d1d9957c603f95f0a953524ca545801af3e)) (q (ReplayFast.packedGroup 6 0xb647c28f830c3616c4ba5866e800b000c06180048247000c061c5ed1f19001600180051c423e940018f571efa3e040ed80531e42030c72c81231dfe1fd40668e78824759cc02986be818719ec2c988a50f72030c7c181b31cf1030e77f98970245001600280c31c61048e0e0812281873eb403a804900a603a2002c1db000a030c2b38f6301a239fc0698f2b0f72398a2b3c0750092014c2b380e91ebd159e02480530906159c7d881db00a6144428384ff0a1a06cc7938e7d0f72034c72e45679f4a10f433d8049075e1aac0ed80530ebe1d740ad85670b9e162c2d585691e0a3c4c03a841129e255c4748456980ea15a40e080e91e4d15a62db843d0cf6163c2b485e88acf3c3c798868d03822cfa241c07501d3104404c40c3800a0ebc7d286ab03b6014c3af875d02b638b471a8e1f0cf6173c21e858b0b5638dc06180e90ad241e2074ce2d0b6e16cc70a8e39010252f48088693167d030e3938e391c52061c70d4005890638647d284831c3e10f41d28e2d0b62163c338863d075e1aac0ed8053068a0cec3ac83410a1a030c452868d1892382c59f8dc10c760944027901100f648f4a5e8f7b1d0a03a471c8e37055a001435e8cac89073e94338863d0d56076c02984830b1e159c34685f3087a22946bc84110c76033472f463b967e18f41a2833b04aa399462482350ddd17ce2c786710c7a0d1419d85f3019a095473b8e65033e3bf22f9c3450666089472a8441041a2f322b3c1db1f4a1aac338863d1e3a1a3421e8d7908223c9a241cfa50ce23d8c21e863d0d56076c3468d7908223ea2159c2ad2a69030e11582331cca3852037d42b30f9000e7d2806f05660f540ed80530ebe14443ae85070eb6056c3ba80c30b4e17142c580192182000c33583d7819611b2001c345066619b411283d7087a3ce40018e8903661a7c0668e3c87af3cbc2f981b31e1606fc0668e30818701bc061843d1f761dd403780c3087e221a061cfc70eea01bc1ea81db00a60f5c0d9885711b6211c425940d10d650fc241867b1e15000e2cc8067090645ec4348867000622e49d9940d0f6e623c061856704b618ea443c3d50a22141c23688578566014c0d98857110e3bd40e580cd1c29221e15981c30382033470c48579c9e070472546ef9cfe39c40e08e6e8d7f144428382d880df1dd42f9806f1ec6169c029875f068a1d74199815b0b8a162c00c8189044a014c0d98efd05663c740df80cd1c3d17ce1ea83d78a225eba037cf5b0566076c2da806f1cee17cc42b88b11e3a076c02981cb03821a0479e8e1f1dfa4fbc03994bd1d1a3dbc2f585e480df16d47ad82b303b6014c78e81cb03821a0479e8e1f1dfa01bc9f794bd1d1a3dbc2f585e5115650341eb8891095a435c75f45f380ce542216cc1b308d90ace7ba86ab074e076c029875f0eba1d643ad815b056601047e9859905b2169c7d2843d16562d0c48e8919168a0f0c2c588470b5e17dc2e285c70be62d0459f86710c4a3f5c36f88a085b33f4c15980410d56076c02987590dde16ac44385b50d7e3e7c24f8b4d167218b416c46bfa1aa4e7c35f48879f2a3f0421e849f16711bbe7e985990566010435583a703b6014c3af875d0eb21d6c0ad8693110e3e5421e8b43123a24645a283c3167e18942c588470ce216bc9b58fbf114250dc2e68f071f861bbca5848878d263f4c35580531f4a10f433d8b3e8d7f16d433d954885670acc75a94df1e850ace75a82b3087a537c7a542b39d6a1aac0298b3929be3ad435f86ab00a61d645a181db16560acc3598b4109b2136c59d988516790ace75a805305663d3a3bac3d52ce51afe02986ab0eb22d0c291875b168a24740ed8b2b07aa1d7c3ae850706760d04286815b083a169c90f858b0b9617dc2e382f11682132458786b316760dec47843bf8eba1d6c2ea82dd0e3500162c986950e4e179445693b3119a1dd41e283bf0d7e001471847bb9f8e1c9c7ee469f9e2e06fc79c41db87da1a7c3dd93ab03b6221c1fb83f31eb5221e71283ef1c3d076e34f83ed0f764eac0ed8e211eae0ff47bc47bb87da48dc355c51109fe115234fc69f00de141c0ed851108d91a7e1f68053222d076e1f6869f03b6014ca41469f8d3e17b41f686ab246e3d8a355c69f07da100435545eb8e4a1c9c79e85eb1ed91aae91b8f5a83b71a7c1f681da8d3f1a7c1fd83ff07da014ca418e248acb0bbc2b2469f80a617b4a978e2d07da520a2f6c15b0b4e3be22b2c75d0eb6174c3dd43478cf617a445693b3045a3a640938ebe845b00dc86a40a18ebe1d741d7973c800b18a400288a280a7014c0e78f52813f1d743ad85d50e31014e05081b71ea65e4404f8ef51c2a0d1c77e845f1dfe08b445693b300a508b62c991f91e05014e04f9791014238541a38efd07fe3d4c0db8f05045a3c4c02988b088bf0ffc782822d1e26061c78a8f29115a22c49d980538f5a014a0c3c75d0eb61cf422f4053806e43447488053055a040c07081871d710d1e050809f1c2a3d4c77a9791036e159477f8f031e9a173c78786770a0e0eb40ad85ad09fe1d7c28883470d3e3c542008f05045a102478993ab1e5210cc2b4d1ef115d159602b80a1013e38547a98ef52f2207740db83d500c215a42118f030d0215922b4cf03045a3c4c2c883f900c23d3402b856923f23c3c45588b10b9a50343d68f151122) (q (ReplayFast.packedGroup 6 0x245e007802b004200641d68027150a0edc22c8a62902f5b44735416f836e003c1d783ad0aae22543e79365102e5bdc7b293711cd600e4051859d08b216dc427879902de48bcbd589c102ea254c10692912f620fc40ef929891e30eb447892f69203409c54248f1875e0eb497685ed036e003c1d683f707ea410498180d303b2034484f925f251e438c2e191ec91b7033c23748b9819602f427a89908bdb003c1f680210032026400785ed20a60ebc45c88cd87de412245cc3ad208117b600783af075a22e42f688950aae22fe1fe83f725d917b600783ad0f9e17b47b280a308b2022c48e48b9801e022c49445ed875a17b440b92f68bd317a4b7b48b585060d9cadb48abaf5a52da452c3633025228e0ab81590ffd224644a87cf2455215e1b09890888f09949ee43a38a56111c735400f8746215c54280f5001e00ac00c80ff22c9215e0078857110f156c2ae8fa31f4a4e0a42bc00f265921263ed87f586c218ee14182fb24710e8e00785570c760e8c1d6984a8c7718ec3fa8895102f1f3c9b28f65088a39aa3fac00f0aad1a5e20f869708391eae1d783b109390e8e00785570c7622541d18a5c8eeb02f4a6d46bf8f9e1aae44a85568c77003c31d466f875e0eb4b30463b875a4bda007c00f06be14ac33787750c761fd435588170d7e1eaa40bc52b06be19bc31d87f5102e2a123fac4d909b62a843fa8a848d5717b431d866f0d56205c5428a7f1092053450a48498fb65e9240bc66f0c761aac1af852b2b822aac3fac48d204e03d43dcc7d110f2128a355c4d50d551ede2f687b3912a1bba3bac52b075a17ac3ba87ab150a1bbc44a87cf1eca028c22c8a5c8f571a7c52e47758bd6003c1af852b0b0615f42ba83af0b0e0eb41d188950d7e1dd43778a65204e1f5c4778e6b08b2432cb28862f156e181c06984208eeb1afc29595c115821bbe29c85528d7f19bc26d869f2b8229b2337c66f075e0eb420f80d1217119be1d683af083a19bc303863b0d572b04ae08a848d2f025c308466f8c760eb41d7841f0d2e19bc34fc52d2c6519be015801901fe0eb43378a67151217ac07a914f01a6110483a466f8056006407f835f0cde1f5c4778e6b2a6219fc52e80f5225919be7b280a3245629742f5866e8d2f160c2be85750056008400c8587075a009c55b869714c617ac31693048d2f160c2be85750b0e0eb4542922b0fae23bc44590cb2ca119be1d6866f08824c12337c3ad213d18ee1d685390be622543e785ed1eca028c22c922b14b917ce29585528bdb0d7c276c7cf26ca065eb5b8f64801f065c524800f0be6155a007c00f06be0eb43e793651eca028cb5b8459146d003e0cb8a49001e0ebc1d883b30fb622548fd8a450a8e5e3c2368109017a13b22f5c43f087a3d822f4d3971cd5127632b846a87471f3c9b296f7093e4dc20cbca3f06be053450583732e0648aa06dc6a701d659e2007c00f0bd228dc2f5852b0ea600ac00c83ad147e123407f922b01ea1f348a987b322c902163ad85452705003e2f48a370bd624042958753074600ac0108019075a009c52285ed1492154c44a87cf26ca5bdc7b294b726e239ac0758039014610ec052894d0d4e111431986291062127434b80db102e21cc00794bf137258fc86689172a4a02640428197202517ae29e8a450bd617b626b8a3f2b82293a2f4c5ed0bd117ce44a87cf2dee03d451f45edac6614b42f5c539149117a629583ad2c6614b4524984b0aa517960518f608bc35ef493b45d98e821b4a2dbc49f078d16c616b95228b5703d4582458f80e653c22b4c061006a3a5a2b3c5950bd113ae1ae862f0a3a1d9a22fc43f1c8d0d1e1068e5285b3071c93c42b3a75602dc473427187de212490e422d845a2d6c6fc85e11b2508b61168b590bba2cba116c5df0bc636420edd3b50a5e053a0cfc0430789030e297989480df015c0018ea728ed014e1af93891cd5001602f81bf1ca5000e029800311ce22a428884ff016e116a001c15b000601bc050858d018617b40028fa503b6067c7b18f2b006e10f41e1867f21a5067e0ad800300de02842d5858d00a6399411594e5018617b400280831f4a1aac0ed87590eb619ec0cf843d045a4ecc45682711e660acc80882dd1e6a16cc39385e485672cac79484251e6a061c78c4271845a212c408843d006e19ec0e58271168a2d0c9068488833f3cf47d280051e3a072c061867b02b6000c03780a10b1a014c732822b29ca076c91e82dd1ede17ac2d99187068e0804159406f8186000c2f680051f4a076c037867b0b1e0b6478e8efd033e017c73b88b508d23daa16ccfa50186076c00280030bda01bc33d822d276622b42758ef50396117c7a8406f9ec63cac78380370b3210f403783c28187000c2f680051f4a076c7b38fbb006e164c0618f0b1e5e048e0e185b70d021762061c15b0eba1d7c00183af02463f2c2e7858b0b563f3c0028f67006e17b47dd8fa503b6014c73281b30456030c7978e830d02016c04687ab0f5a204445882711e523eb41c793512a2e3d2a091c00300a60d1419d863d02463c2c45f8e6482473d9c00185ed1f76164c00281db00be22d479740c39e5e000c2f6800503963eea001c0031f02000c7ab81231efa164c7d28005010610841d286ab03b6014c28885070eb210f41168d7d146a2cac42393b3038622b479f8eff1d0a) (ReplayFast.packedGroup 6 0x245e07a916e8ddf003c571469786ca0e821d9c6ef0afa15d41d783ad0d2e18f44b3802b122e14e451f889326ba0eccaf6837d1e0128fe48b89670056154c28c8a3e87674d749b0896700560ebc1d883b30a72051c0a495ed021202f4bc7846d0a963ee455a46ef92ce00ac31e85830afa12cc3358967005612cc1d783b1019611b42a3851f0dde224c44a936126ba1f3caf68ab5153a3ee418c90269cc73ee453049a9932218b44d44e5d86a654c2550c7cf0931154628f8550860b0c14b07498386fa260a4f8c351311512ce25990c2939f0d5cc4544b3a77e597c2598379154112ce29c854b31021b741c382571cba1f749b088271102224c72f89cf022612cc2748552939f27c4b5d89ce9cbf0d845274e5da7fe3ee44f84e59801e26a272ac53906fa3d5248cc3af075a246482683f107f240e248cc3af075a4b9448c930c9c9f0e3c0a74e3fa04e03d48f14dc182263b7a4b0c38d12c12b468be889485b30b649674ac9865e5c4a560c51d0a3629ca165c38727ee1e042a482ca95430df44bf45518aa24ebc24c4a8987160c0c38197e32fa12a161be9840949f0c241d04a1f822a622a4fcc16504ee60624eac2fb138112761d783b10a9612724ced689074124a60018ee0920314c4b1944a5af525654252481f811604ca14ec1330f8a20fc1ca428faf4a044cba1402b8056287c1a8965d107a1f3c0158a1f06a22402015cad11b8200ac00c80fd149e0a3c6e089d5103e27e413b829c903f2754544857d0aea008400c8301060624a40c581b115822a141099133224a06e488a429d949e0a3c4ce8dc113aa0d5c544857d0042006440f829d05322a14560830d060624a40d889f90322446c0e281c71fd6448c3038098903f207c3d08dc113aa2a24b7b94bf1592145cafd4a858d722a12527ca4f15920d946e089d506ae2a243b695fb0a2e04f410987cd26c22a82568cdc100252a86b8997d115a25ae44fc4a4f8ec2293a532ce6b272657b2147c28f277e2b424b0c65904a90a3e1c28dc113aa0a3c29f838112c20c3418189292e3627e24b0cdc113aa2a241d0832d06ca2b242959847308204240888aa11c7e27e2147ca4f15821dcc3aa83851b8227541ab8a890afa00ac2c3875906ca258449486ad13f20a3c38d8e4f04ee0dec3738eaf06925e5cabc496186ca37044ea8a890aea00ac00c8027036e062cc1f8a6529e6258405d8165015603f48374e4f8056006407e4dc19b8224a41838361151200ac01080190d5a27e408e811101fe43fa725c1ef04be519a71bc307138137066e0830906c200ac00c80ff149e38dc19a83a09b8300ac00c80ff1b820bec2be81b7004253044fc8a890056047408890fb21fa440c0e081bf09ca441420d8fe89b8306dc544802b004237044fc811d022243fa6e0ca891d260eb489b8e9506c215d400c858705060e0c6e094e7091e0ad4baf821d1c3e41cc8a0844514c9391e1d783ad0841390617d91849c730d846e04e378d960da415c4e3585060e2cb924e318cae1a3a712c6b30fbd388690191f1037e402a70fc3b1075a02dc9d34e159efe22ea705d2f7088a42aa6e0c28305f60ae26c8c3532d5535f693992b5037e418a6bcc28305f62f361c182ee8d57003c5398019075a009c05d8971015652dc84f90b70f9e10f43554a8f861605d415d4a4b86d61db24e4ca3708f6292a3ccc799151e00ac00c80ff13922cfe8b283ad22a60ebc298852f076222e421f8ee920ed22e628b83af14ca22e446549c98f3214bc544853114ba0eb43d5855725ee225424f87cf0932272454ac3690ed92a2607a8a8494bb03d452e47ab8a2e0ebc1d8847b01ea2a2446587fd2b9e1eac05e863d2ff92a3e3cc8517075e0ec4007855d159211b40658a7f817a13d44d4491f86fe56623ccc02b00320eb43cc938306623dc43b880ff1d66127c0078a948f330eb47ba802b00321e6424f80ff1d69211e0ea94c08f333edc1d68f750b3a000c1998341123e2cfc4e482b714fe2f3425683ad1eea000c7778043075e3e342be83b3033e211c427940d0f3205c40db88bd1e2e0efca2c84d294ff2a3c3ad8a9d0afa161c53f87191e8d2f361d78f8d075a2d167ba83ef1f49247e0018eef06660d042be8021167e272415b82ff0e8a0c2c7e3891f298206f478b4b3f80063bbc015801905220a5c0818eb492670e2cb67454fa7d6153a22ac3b1075a24cc0078ae30a5e56ec4ba826706e608dc22a8a789677077c0c549678a86245c1d783b1075a11b42af80d1083e259a284c5090abd2cae2978a518a8a157a4b3c52f001e29424a9c95314ce18e44b349538c5a18bc4a94ab784ee568a555c1c7037249b2516c00f1459298e1c2941e949f003c564459b8b36624a524c52f0a82157a522c20b1dd5285610585ee9417082485749c186c25c4a472c04311c926e629c83791f9924762a18e40801f003c0b788f191e20ebc1d883b3122e221c2ad855d07de3e247c68514922f0ebc1d6987891e30ebc1d698790bdb0eb42ad855d1eea3dc49c1416f8bda003c1d788f102de0ff42f583ef20920fec1f783af122e077c98e491787de247448b83af252924761d7922c922f034406983fb07de06dc1d780430b42245c0f090e52142026c104893923d5245e1d792ca82df23c42f6816f001e245c069891d129b0fcc829491d875e4c4a48cc3ff2dd9)))) (q (q (ReplayFast.packedGroup 6 0x22377c01528f11a6e34d97868d3f1a7c37790a5087a4272377c441088a4bba34fd325215e10fc97d44b386a25aaa24ec2832a6511d641d965c87634d84bd240218ede00aa007c00f123a00821d7c0f52e4d0086010814e860b1c2418241458a8a1dfa015c3512fed009e0ee8222804323c44a68027005612cc29c855511264d7424e8021028a1bbca6e8faf1cb105163ac88f1129a009c01584b30a721554449935d26c2127400783af07620514395837d29ba051c0a48113017a11d455a414591e22534013802b096614e42aa88950f9e224c9b0802106c6003c1c2944d03ea1e647d780bd028a05249ff849902120c6450189df027a1a7c171812701a2388a395d361075e0ec44d7838129963ee42a389968967003caef449d929a009c015849d0a7223c40108363001e155448c889715b21e742598ad312a64fdc27c8771075a1a9c36e872a929b009c51f4919893a0e04013802b0a7223c400783af0aaa224c9b0935d0292051c91f80bd02121b749788fb9154923c624e80270056003c1d783b108d611bc2a58547017a23c456c8aa51d1e147c9b08893306123c6013802b08f60ebc007846f019602f41d8846b0a9614cc01089191c3e29e4478899092331bbc72c88f1a6be3a3a46dc3830d3d22e617d93de906f0dfcc444697870e1a5a3d5d0df30664ada3ccc38527311e3608889b88a9f153caab478186b6409a34fc2fb243119be1c08fb88bdb5aa40dd81c924e1161eab988b9038e06e492b457d86fe20da2bac3652fd50eb61c387808547032c12940218042003c1d783ad05461e32165c6070d210a8e00783af11b50086013802b00420a8c165849d801e1a3a165ca6d13910a8e010800f0afa15d415182cb0d1e184a165c3ad093a4bcc1d7930f05460084007857d0b0e17b40f0830d0602413c165871b07e6295c4f293508bdb127496842a3893a008400783af075a4c3c99b92f3265e0fc41518e4d25351276007868f001e0ebc48c87fd2bf5115610782092535091e12385b080430ebc007846f017a0ec4235854b0a665b84013802b0a3e154c44993611d1e0082151c00f0d2102161a28ac0804f003c48e4021a9b62ad200cd22f2d7e5f32007c00f010a1a7c015400f801e02140a6802a801f003c010852b003229ca010c529001f003c32b8021146602140158027054656ec5164027810a00ac3e693611d1e02f4013402180421272013c3af076250c2010c7ab08a90066042802b12ce156c2ae80210032009c3ac95bb270602ec0044455810a00ac00789670c7a23c42f6894d0cde1154af688f50f9e1e6421f8a5d26a5253652b8a37087e0d44af69715027d251e39c8692920347948fb81bf200d22e692281bd24f9221e21f90b28f57195c0074435891a03d421a88348f330dd4beb449d810a00ac4438966810b127429b80850c7a0ebc1d895ed070223ec3f08149017a11b42a395990a36398a24ec00f093a021453c851b0cb626bc1be83af07620c7476f80bd022611b42a38ab48d7f4bdc4a693128d570d8472046838416423222ed20507af49040e091f487671afc24c4213a082084c82442a5817a55ba0b7d86b2bd9021628f800f1202127454e400f87620eb40429539010a0f5c4ba802b075e147c007854b0cd229fc36d408587ae25d40158085076605bc15243b38056152c3ad802107620ebc23680cf00124e0cb8288b90f562cfa152ca7308f62b5a0ffd4750f05021634183d7076600641d883ad004e07fc042845d078202ea042c52f010a0cc49da41ff83fe1a0c0158557113e210c1529411128d0a962ab889f1086225400786ab0f9e0ec41d687992a720a923ccc3b1075a0a8c1ad851f1caa04fa355ca2d12a625c42c1c3732e890a962ab88950f9e52dc533826b2dbd0a8e4a394b7141d084e1f8906083ff07fc0a68683005658cc35541ff87ae053401584b3076615d42c384f903fe1b443cc41ff87ae053401584b30d065c14280836530a6084c33483d7070e1d6c2c1802703fe0d2415282a3133911763ad85450aba0ec41d6938308ba24647e84953801e2b5a48cc95315ae25c43188a728d5757ec355447388e61f94522468387ae19a41eb8975005612cc4d0863d0afa15d41d783b10a9611b405e86830c1e034448c898b12ff147c27a46838056152c4c185570a960ec41d7846d0d060344723468391321e7c4499361017a12cc2be8575075a176c308868321960e1c29c814906fa0de44d4897f06021a5a4c1c3b1075e11b405e802b0aae224c9b0853902920dcc4c14e5581464e9a571c26327191e663cc933c810b14bc04249a192ea00ac1eb854b0cd2268428f83af076211b405e8e5492eb0f5c1d9854507620ebc2368021019e1574004808487af0f5c2be85830cd618f44ba4a3f8a3e00aa4bac3af07620eb406588cb08da115c2a38543014602dc0158a3f156a25d48fd835b0a3e4f1251fc3810a3e56621ebc57d0b0619ac1d783b1147e150c1eb4ac18006088251fca3f00562b0454ec63d2ff61bba536c47d08ee299a530d6232c4128fe51f85430056151c29984f9076618f4afd8a610a3e1dac39a8a9c94c315f42c38719153a146c53c8a6d2e5e298254ec3af0aa6224c9b0935d2bda2b6453c8a9d08f64c4a54ecad9146629e455a855908f612bc99f4a3f8afa160c33583b1075e0f5a0c9c35b0325) (q (ReplayFast.packedGroup 6 0x39a487f4e7581e600a400b8e6701fa4512738d7a9142139be1ab98049cdb23bc421983c9cd303d44e24e67802e00a40b0815b2db9398e2bf815d0b12058417782f507161c6272cc96b127a1ad44b64e5581e624f2726c5452c19391e38a94fe9c8360e417846239c821e1427c8505276a0cbc3114e4186560cdc9da84fd0c4538f638693e09c531c445364e23834a4f7a03bc07700fe232a70fc135026e00b477296369c370e141b083a09c232fdc5ed95c117e931f62a383e10db52d16ba096f6967f399c0a344f38a5203d448c83b70fa61f444318879089213cc2514b3b84ba08da59ac7cf2e1d2cce1db852109552cb6b59846f02122b9631e947295b3168c410470b8e221c2c2c54ad786ea2b4eac790a900552b062a184cd09f6157a55ac3532b5128ceb0d8a331f712a961f0978e953b1c043618a2d14d929fe1db8d0894f30d44c00802a94e703acc394a6d8a921dfa533c37514bb0d34295980494af14bca754a4586e62906ba18146947f0d44b819026894b149407d84a4946f044c9254a3390f21f72516c6630cba162a507c0350376017c754950c94075254a3849e5837e48824efc3f508fe508ca8449c9806e0ff402f8ae49373083405649af8e0648524d4c5190aa5268629f8990932f14ac4cb97d6933b3d944cbc0a328ad26461c0936126ba3a3c3bc80bd0c7a52624c5c5391f99260e2a5842f0cba11c2007c00f27e125d6007964c92e3003ca9f4967801e5a2a401c00f1005073600781cc92a7003cc0a494d801e5d5a48ec00f2aed245600791fe917b003cac448b1801e54aa456c00f1eb9226e007971690b3003c889470d801e1c32174c00f05d1214e0078eda8f77003ca7746fd801e1bf23d6c00f2c611d7e00795b28bf3003c2fc475d801e51022c5c00f0b1500b6007802c8e3f0d844ce458f8a921c043bf456780922cea288c5232b91143602583cc8a0f290417981ac89ff15bca7044739c36000c0e28edc88bf368465298071b150efe03981d929e106862e581d92d85067e00181c7039638420c3c4c109c1048e71484011f21038638f883c814314acbeb409f81a6087a002c20b000900fe7db803f1f8e3d4c3a2809f0142000c7778f3903723c5c09184e0813f00fc7e38f53077e027c01f8fc701423e347a985070a1a061c2e3894d01c20b7c26581a1005e2d120c3c09f01423e34283850d030e132426981a1168a54740cf41a181423e3404f803f1f8e3d4c0f0819f9c7a0fdc7d2418789c23eda070c75d0eb6171c38c409f807e3f1c7a9875b01c212b41df81871e2e075c04f8b371e8e2cca0c3c00f1ea602847c6803f1f8e03841df875f0eba1d6c0c38fd90b8a3ce40cf858b0342294a1dfc7451f6d0686256875d0eb61c647a38a4c833f000c77785a51eea11cc7e94187814218f4b3940e181420384b3941238a0e14340cf40e1801e048c01f8fc701423e347a980031dde1d7c3ae85070eb214342e280e1122a2cd4a42858b1fba16342d28f75030e214c45e8f17033f4f94269985f077d061e02193b30fde067c35e817081c3000c0708eee824700fc7e380a11f1a3d4c0018eef165a03860eb81e11e2e38f479c88bd006a21643d7987c807f3edc0508f8d09fe3d4c01f873d077e3c5c09180031dde16540508f8d1e8a17347ec8e751f4900fe01f8e3d024602847c68f3907f216d40018eef01c2159c33e8fd281c30fe40018eef00c200d491a403f9fc2048c7a98187007e075416d947b291100fe0508f8d1e2e3d4c0918f390a2200fc7ba845f1f4900fe03880031dde16542ed94911fba1eec79481a1115a03843f7803f1d69144605084ff1f19061e7f080a11f1a141c2868ed509a612bc0c38f17113613fe1fa8fa4830f02847c68f5303aa01cc596809907e2012c7ba41238006061c77740a180063bbc05081231f8e061e0e38f38824702842c78eb5036e061c7f08f5300063bbc28883330a0e0cec3ad83410b9252147ee82bd052e048c7ba849f197a3edca3e87450c2e32e43738c7d05f20204ae785ba824700bc7db40a19ea63edc09180a11f8e1724a3e94af005e3b5475a81e1024e38f2050c1231f6e061c7f08f5300063bbc2ed85950b66028427f8eb5007e1fbc4568fa5080238f4a4887bb0bce1a0479c44ff8246144427f878f08b602847d2840101a638f2050c0031dde16540918fb7030e3f847a9851109fe1eb476a80a1007e3ad43c7845b01a638f40808035297102863f287ef26d622b4a468f291e2e3f740ae85a9014100fe0018eef007e1d743ac81711e3e0a447ee874328c11eb67db8123030e3f847a980031dde5fe4260856f2a1e50a47ee8eb51e524f5478f4123923a38f44a980031dde3dd47db8f3902463f1ca3e8ed500ba3a6c1058fd28247247471e8fa51e72254c0018eef1eea16840218fb7030e3f842d981230d02552478b88b111a61eb4260808d00ba3b5248ec9531eea3e9479c845f80063bbc22f891c92a73dd44a98fc707f63e924a9cf7512a638f41fe8fa492a717247ba8fb71ea6000c7778333068201d40f094f1290e3ad415e8f091fb9061e7a981871f6d25363ae875b2db124760698e6c8b1f3ce40db80031dde07140dc8e3d0b1e3c5a48cc0f5027523c61c39766911f0cf419782b48f33071c104888e842b059410a476f801e02c4a5545ab81e616aa395c00f1db6) (ReplayFast.packedGroup 6 0xdb440d87ff29c60e748d040c38a7e06ec1c180c3020a0ebc4d8814d273a27d21d7c0290706007c08e8589070e15fc38d836d075e275c3738111073a46da1d7c75504ee6094c15896a820b030c3e781bb0706041436c87cf075e2744bd48a80875f1f3c3aa81bb06da17bc1d7872113890ebe28c83ae820b26c4bd489ea818714fc0dd836d02ba23d43ed8149017a0db44868778804b06ec1c28383070e0db401280c312da2b7c4ec89fd0e5a2692061c10503760e141c1838706da1d4c29c80c313ba25cc50089ad06b207bc13b87ff0fb64ffa061c1bb01860e0c1c2897d0def007c014811d02220e748dc40c3820a14e428e80c30e4a06ec1c1836d02a2007c01487510eee57b434a85b90c8a23dc35d811d12ba23fc4398dc10ded25760ae895d249e0b1c8d5495d82ba08cc088919e921b18f43d582350466436a47bc1050a3a06ec1c1985113611d4608281bb070623ec3f087512d7226c23a8caa111e905060f79414820b030c36c81bb070a0e0c1c3836d12ba2b344fa89990e5a2742012c6a7002e00940dd832b0ee214c405d8517005204141c28383070e0db42f7875113ba28044d68a7515320d5413b81ef028202ac07d87cd1c8620b23a8c029002e04143a889b1137a02ac10197da8ea30d543aa8751132627ac52c81ef2fbd1d461aa875502b61d444be89e903de050405580fb0f9a5554837475186aa1d540ad82770e5a2634bd480fb01561f3483797d320e11cb613b8755304a1f6cb5c45ef83760e0c1c38973127a25044aa97a904075b9c3e640c38d4e06ec1c1838706da3a0c061820312e624f44b5894112ba1b9caab982911ed080e74181bb070e0e0c1c2836d0406275c56e89fb13460d543aa827703de20b43e694b7307e29aa101c6a701860e141c1838706da0cac2f787710a2e1cb429b820313621b9c7d5420386aa1ae44c9820313d51cb64ee86b9153117be56689f5133227441aa853f040707bc9e641bb837617bc10185770b121d643698e831fb9080e0dd872d061a080c5e68904840706ec2f786d90e5a0c341818bcd0ea21d643ad815b121a24bc4988925121e0d6428e827706f63bbc79c8203041620b4b9f472d83760ccc1d045ef83760ccc52781bb06661d642f783070e5917be0dd83330eb21cb40dd85ef03762f360ae815b1e723c5c0dc8eee8bdf0bec2f74683856e036c15a45ef925a243c2c4875b0afe1c6c49886e71fc106ee00b815f003e058401281bb06ca0d2400493f3017517662bb85890dad06ee0dd85ef0bb225b41b0893d300e25522f7c15f003e058475583488bb306ec2f780d302b6176434190970bb3056c107820d240906ee2f785d9073e1e947428361073e1e945e68e2102ba057c70b81bb019e3a34127897904b64a0a710c5770b121b4c0ae815b120a39647104bcd873e1e941b08bcd120a3a3449e4bcd86c21e940ae815f003e00a47428e170376033c746824f179a26c44bc811d1c3f04440c891949c2f05740ad820f120106ee0ae815b0376082c48041bb82ba056c8478fe303764202485d00d037e47d22ecc5ef0aee057400b815f003e16240b0815b06920e840048e171c3e0534051890b1d12079c18385d902b63cdc7768fdb04163962485c017003e0c341818309125e2414485890f121a0d6c3a98f6503de0df4c0d4e89925e3d9449285390a56589a741ce7b15b6276435c8a909cf73a0c4e286b313ad17be7e885ef272138867108e7b249a06ec8144e55a24a44cc0e0917288bb05740ad845c8f37483c93f8209213117be1b0815d002e007c0ad879b036e0e7c2c38e891d22034404c841b0832104c014801701fa057474a81651caa44dc85d9127223a17bc89c4e9582b6482a748c3610f360e7c7448e8d873e0d840ae815b1d1a240480e81bb24893a360ae815b120200a400b80fd02ba05940dc81c51caa3faa744c15b02ba24f4744900f02b605742c381b7002e007c04c841b24f53a260ad815d02be096c4bc824f01a24962741c6b50d7a2a2a3cdce8306c2020c3cd814d1d122b1428f80f323c652fa744c79b1d0f14acbc68e6a8f3727640a6852b13a214e43cd8e6a9d0705740ad8e831d0b24bc2958361121a0e7c0a68925297e14e43e687d726c223bc9ff938b121e2f344964e83873e078a73fc3632bc539f61b595e29cf707140dc90189cf3007c014811e9c8305740b0948a979b057400f802902c20e0c7208bcc9cef5cccbd34e6d8f9e26725e6c15d02c22f32522c375148739b4a1a46d98db203d436c89b781e6271236cc14d0db226dc4e28a1106e639bc2958a908db300a400b80fd02ba007c01486d913660d44b8783730f9a1f3c9b0883d148626c408e81112d7243ec0a1839113ba08c49df8978948726bc01589dc8db326dc1ab97a90f9e20f436c86bd2cba28a236cc5770b1226dc36c9178936f295c26b84db148a26dc00f857f07d615dc00b94e10052040c521808301ea39d2521c9b7003e15fc1f58577002e53842c480290936040c29787590ab6053408f80f51cea034c0048515084e149452189cb13661234b87853d02261f34745883494870d5c71f49b7936e290c07b814d051e281a73ace751cee45541fe91469cef0fcc1fb91489ceb3fcc7f883ef1fe9291652b84d714f6271429e8113029a28440798a449cd3399c73a8029002e03f400f811d0222))) (q (ReplayFast.packedGroup 6 0xbbe177893d8a560d441b99665300a272a177c15f02b64d5c1b98351072a20f49b2966505dd1d0e73d81bb2cf11cf60b0815b29d906562a28743032a1cf23a1c0170052056c07f87348e7b399c00b802902c2056c3a18eb68e6b1cf439a82ba87630ec436c8aad13b23a0c548848d09490ec6556893d06ce25e44be83b10f9925f6537852906a2057c0ad813f0146087a4bcc93d06ce057c0ad80b7043d24f60a8896d127a0e644aec83d0f9e5c3c548494985fa388a49ec26b04ba2b5472689a4920714ac96b95d511ff1a9c41e8a7305751bc60b0815b0d0512ce09e972d0f990bbe4ac888b154505460a886d90afe057400f80290b120584259872305fe399c195811f05dd1bb61ba83510a561bb2259c3512cca054436c84b306a227bcbbb8ab08ddb2054ac28a788967057417f894882a30d440a884b311fe0dd449e890315b62a9c29d8a3f14ce00ac02988151076165c9ae87792b86186c37886ed2b05252673c82f4927b23fc1ba893d15a62ab249ec8ff06ea16242bf871906a205740b0815b0a562b5c40a8a790d4e1ad407589cb057a0cacc2c48ff95be23de56e835111ee20f4b2e48f7a6ca559454c44b391ee2ac450084b310764d84aa748f786a205840ad8375005620ec41e935d0f9e4d9447b958f155a2054b7b8f6527161a9c07580a313960af4a2b836714be02ac4ac48f7954e486c4fd48c98a8a422a3d2c83b26c24d743a845d986a65972161ca430642568a0a5c53927fd030e16180c3004a1e940a58a250bb20bf44fd8a8b10370dbc51f4815ae3e0e523d2c2c30aee162439287a50da1204e088953c8f4b1c9416180c3004a176415581da8eef5c3c54c47519d1e5db4af6472d9282395c4b94721a0ba4754093916e8def268441d45f3947e2a422f7c5310ed50d2e29c85f2858717bc012814f0586005c014816102b603fc15e834b06d21bda389c11131151bdeb2e883d0f9e5c3c4aa837327525c3c52c899d15210b0e0dd85ef05860dcc14e80832cba20f43e7883b26c20dcc09c80a3027a139c72881488bdf052c0618025002e00a451289432186286c1ad85ef05fa26cc07e80f3142239c412585251c7e1ae43e8832122d628cc43c8a172e3a458426a83fd140d17be1ad89e10222622c508423b847608d492344918dba1cba0a5c0c30616052a161c34d069e24f2103c111025906ee07a89b682630e340ae815f1c5d030e3d280250262030c04b8a068187081c061813103761e94c01857f0aee057404b80d301a2183c52682c304ba261c1298e410cb2278c72b8a528587056cbb24207818604c40dd87a5300615fc2bb815b012e034c068860f040e261c12e9764840f05740af858904a63e5c32c88c883771e9404b89488263030c3d280833006176c012857f0aee05740af83ed0c1e03440dd894312d604c436e8351040e0db41b8824f126d04c616181310f824d84bbc946f12e50b0e0ae810902220bd44a041bb83760b0c1a781090f4a007c068808302ba057c0148161023e04747cb85ef05e2130c38a837309221bda2f7c38b06da0d3c2f7825d0def26b429f8b3e8bdf0db41a78abb07210b0e0dd81090f4a007c1f680d1010605740af802902c2047c08e8f9713020b0c178838b145e0ebe389977885870df408486dd29f61c54517853f2ef21f8447d96a108dd06ee3d280d30106600c0ae815b03760bd42f7815d05ea176c0ad834f05860ebc0ad837302220e5414e883f01d61e7439886a7057603cc4d842c382ba0bd40ad86f683771e9406880d33006176c0ae815f02c21b741618f9705de398c38a836d0e421cb456e81bb13451cb61a78207840e0e52390c6dd0bb628945179561247d0b0e36e815b058617be2f789e08587056c16186f793f617be08883ae85870d3c16143afa34245fc104907a85871cbc46e88432cb9081eac9872e83770974ba3923e825f5e0c01540c3b00618243d2802502ba057c0ad80d103764a0c061824f2df604ba0ddc0d1004a05740af873f0296399c195824f018649ea0a5c025025f1b640a7410584d64ad2061c0c3126e2604135899e8187030c4a1826512c5030e12e825f144100960dd8383004a041419583091cd2030a082c0c3004a06ec1c28383070e0db4195857f003e00a42c4871b020a25cc4d6812f023a05742f783070e5a24c2097c1ef02ba05840ad825b12620c1c3d282b501060ebc0758111232a45fc8db8ebd025e0b0c10387c5102904162c481bb070e0e0c2bf871b018600941c2836d02ba007c0148105060e047437b853f0e42242449686e702224674118823302951c860ae815b0e421b9c088918f03724672390c96b04b6268a37bc15d0e421bdc37389a30e5b064408891928e4324b437386f7822246a22f7d28123420b1c92243af803e4dea082c02502b606ec19581610209030e01281bb07060cac0b0815b1282030c4878307020b204c15a40c387060e144be825b01860c2494140c387060e144be825b065605840ad810501860e7415b410582b64812061c38313f616241c3857f0e360e144be825b036e28040ae801f0052056c06181bd201e4a0c95c92b10dca521408e89ef0826106c26740c382ba493a012c02503760e1c1c186f71401009601281bb070a030c49b8383070a25f44bc8755003e00a408e8111020a1f6cbbc410587060e144be827706aa) (q (ReplayFast.packedGroup 6 0x56c014845d005206dc2bf85771c55005e0ad8029036e005c00f80990c0e11720adc02902ba056c807802902ba057c0dc8161838a406a0afc02902ba056c4854131837e4032061c0cf049d003e3a180c3001e03f6014815d02b6484c0dc925a801f030c01482a50ab228a40078a1b0a3a06ec1348a21026228bcc2880fd13c1003e2ac82a502be030c014857f0aee16240b086d90da61d6c098838d144206541348509001e250a369c55902be1b6417f8a2913c228bc1bd81110a7e611c07a8a108ab3030c2ac8028854b030c01482a50ab3099c0dd42a5818600a44c0825b0375057e061815f04a300a40db857f0aee06ec22e826704b61844098898082bf030c01481bb04ce096c0a8ca2f130200a40db831501fb0e2412840c38052117494180c30e8a4aa2061c02902ba056c807845d036e15fc2bb861508364aa2014c743029e0a940618e7d029a15dc2c4815f0db21b4c4828151145226cc2ac8017005203f4079913282bf0a94061815b02be4d5a482c2a5018608040dd424386fe090a2acca250d6a26ca152c2a50e862442152c15d06a20a9449885590376097438d89088ab30a94498853f06a20dcc0ae839710764d849ae8e8f0ea21de405e890d12110a964fd835106e60574495839710764d8448286f1054a2494927890f0ab20b1caa792b90e022482482c905125706ec12e89fd121204c44954905920a249428f93f8920b24b42bf8577120a24ac30889d913fb09ac0dd49d986e627ec95885dd06a2599451f89d9165524164fd838f1cfa04c44828909069e0974b3292831242500c18a42a587160a924fdc743122205440a749f5872e5ccc41e42a5a8061c0c15249ef813600ea4f5d62114c24cd41ff905293d318b402949e58e8245122f6c5271569070e2f696a923ea070c92049e38cae5a5a4eec3671d75276653d84d51475275e084973892cf566cb01877e85cf06044b342e185ce0b841a449d182b600b40fd875d221206c24e5c0d900c61e224e2c063013654ea4dec2892bfd26de2b393f50b4e056ca8585c90826184c30a96f312a926c60408972935b166c1058e44934b1a9cb3b49a38b461daa4cfc049218d267609a875f2ed12666c4184989327088c676845885b30b64917498d871207d412781a90eb20dac4c3875f026a5f1a4c3c36b271d25f689e81272061115622a9092832b065436c481386f2204a4bcc34d2cc9246629289188a13140428445b7808216da4bac003241125ce001906a92db017c4f2496b86c65e4a45cc38311710efe20d83be92c70bfc71a41738b4205ca1a2c3370689159e2d38566810b0ccc042495d80063b9a4acc3212f7d0b4618d82d0917b151c45e4955916225d24a9c34d2c7525061bc982a927b0e2c4a94939802e5df2150c003054121661819358868b0d1442c49378a921c2c3c1428b85161a92497c5472ee9246e1c38256920755d42a942a582ba61620ddc2a51cfe06ea155c90d21ee08c493a41bb854a057c0ad95e326ae0dac15581bb120628a2396c72d14c5240ec038a108f4b0e24771472d819e087a152c0251286030c482826d04c2258c15289368e371e94b2e425182ba057c12842a5804a250c098837312e605740af871b12d61cb41c4825184a2093c31e82a48e3723fc4ac853f02ba05841a89777167e250408487090e3523fe1a8966491ef3a3c11a95ec807700ec49c940a919314a4beb445d82ba11743bb924f037a4ac23bbc1b9038e49c23a1ce7f004917ce13285f28e7b0daca79473787c2280a36bc76b276a0da436b471b87120be2378d5cd0db11bb61a88529027917ce29f936929b90ec6321947285a70b4caf642ab936606ee15583b1138a06ec9aa87cf112a14e44d443b18a3e0dcc73742ab82a22b144e898071501054600b802902a20aac07f83b10376135c74185770b121b448bc43b18be6054415584d70aee16243688029002e03fc39e84d529c20bbc295893d06e66124beb42ef86e628fa155c15105560ec42f982ef0e3605740b0815b0dda1bc439b832b05e21c5447b473782b61bb439b8941140222ac46489e88e6f0d441b796ab11fe205238dc5f307621d0a177c5f307621d0c2f982ab05dd0ec615586d91cce0d9c1d8837306a21c6c4ae83968e3725b413380c3125d0ec636c82ab1cce0d9c195815102b6095c1d886ed12e50ec60a882ab0db2399c195836711561b642a0815b04ae0ec448182670186422c48d43b1a1161dda155c71b05561b740a886d905fe1cda155c3b102a217cc155871a8e6f007c014811d15810aae36c8351002e00a407f87370d4e0aac40a8fdf1fc20db49c847378db205840ad82bd0656095c4aa86d88e3717cc1b98351072a205441e86a70f9e5bdc07587430e7a48ac4cb893c8be70dcc2f943b182a20ec436c87010e6e1c6c4aac52b0a820d442bb80170052422c1e980ff0e7a1ddc1ba8a79102a24f424f92fe927b296445589548eef29d445589728e372a4429280f5147e29e41b78adf0e2a27f21d8c57f0aee16241d8871b0da225e417e8979002e00a407f873d127a20ec41e935d0f9e48fc3bb49798e8606ec5488adf0a4a29e249ec02b073238441338930876305441c7801700521c5418883152ec203fc39e80c285df0d9c378415182a20ec4177893d06a205840ad83732cba205441e86a70f9e5bdc07590952cfd) (ReplayFast.packedGroup 6 0x146425147fd8e2a1ff435b485d8ca238a23fec46109a51f8e1d583a90a72460a27bc6510b1d12861d283ab07523dcc8c142d185a20b32227c0752e521342224c191059d065e07b84f6800f05342248197000e28641d283ab0a4a03d4251887510f64d843eb813d06323ee2224c007029a284a0cbc14d000e065c50984d7144e100c5158007074a0eac29280f5094621ec3eb87812b762512201c3a50756148c2504197800e05340cb8a311426001c1d283ab01ea1494251887b0fae48ac5958a2a832f001c0a683ab07521d543f18a0d032e053400387e3141a1d542278a09074a0eac1d383a90a5214fc418886f106a217443187cd089252dca5f80a3128a26d49f489130116100a0cbc5290a7e20d43e688e3296e2514add8a2b06be065a3f1c007029a0e941d5853f1322284c43a888289ef1ae42534007800e13dc22787790ed621fa37bc6f70b051de61b989968ed710ac29697e52a721dac028948e89ef1ee452d44758f962182003c0070ef213dc23a87fd165658543b987e312291ff627b8475089e151432b946f1f7a157c3fe85d32c21216e2948e6e89ef250c3dc853f089e28f43aa83a507560e9c1d4852906a220d441887cd10b6238c3ed963d296e3a3c0518957017a56ec54980d501065adc201447588ea001c3bc84d709ee1ee448ac541089e2a6c54694032c1a27b44ca836f122a2a4cadd8b3b12ad24561a8852908665ed4029881511565f5c4e386a712ae028c220895f1c151f8e43f891d0fc5210629f883490670f341e580112e511df68f384a28ef31ee454344f78a7e1d541d583a90ef911d64a687b914f9001e003844f0f7228f2003c433000e11e43dc894d14fa113c1d284d7151a177499a93e725ed0e8e1359643296d002e1a89513297d001e1d1800b000d0036198959c8017002c43f853f1656250a005c00b16562a4c27b835106e6160c1cb896f04ca56e44d3400b80161d544a1400b8a520d441d583a908e9001e1b983a3001a002c00383ab075229c41a88779122a2cac53b8755106620d441888fb10821f343ed94dd0b0604fc0a494f70159245629f8b2b14ed1de62928a5a874714ac1b9844f074618b448a877914ed245648a83732b4e113c1d1862d12a20e9413284470fbe20f4353936514b650d44df895f25fd24561b995a7089e0e8c316892487470dccad383ab0752546c55a853f04ca24541d18a77124b263cadc895087470e941d48479074524564c48a552b72252a43fc7b915251f8e3dc8a8c894b1ae425247b9874a0eac29280f50f725c3a27bcb351079113e27b852f089e53aa3bec02b0a52581a27ed225089113de27b887f074a0eac27e8a7d0a461f8a27ec7530a5624b227bc44f10fe1d4c2a0855f09f6145c1f0978f021213f41c0853f09ed13f622784fd122a2a6a27ec5410abe0f8446584fb28e213f4b70865d0efa03443a196990b4a108a48ac44f0a82157c28b887f074a0eac3f1c0f50f7248aa27bc3ab075213dc3f1814690ff113c1d283ab10fe2abc2a0855f0a2e14b45498a7101ea053451587b90dd921fe22794eb0a7a145c48a892510fd21c643880bd0292383c3f086dd11f65be41f094d92dc1253629e97a50fba220448a494386e628fc54d493d9076176249bc35312630dcc59f4475906a11d2496c3ab075214f4418887f122924ae38094708ef314fc3bc49218c5a39aa48ec3a507561acc291941d1ed11de63a983ab075213dc419951b108623ecaea86730ef121c61f08b2c889f0e941d5887110ee113c441c5251239113e49584d510e221dc490853d122a220c3f197a50226284c2279779153524ae26a887110ee248449285250a562a4a492c53d122a220c3f18865064a3ee2490ca7d0a4a2482438c4d510fe21c427389150a4a29f2438c4d509b60e941d588710a7e14f45598a7d1552249455784a18d66128443c88e92ac92496490844f10f628643eb970e90e321fc1d583a9122a29f45548871155e248443a887b106a1f5c3aa8ab3089e5c3c50c4921874a0eac48ec0f5094521c61d283ab07521d4c359955d10e124561d583a7022612c2255c3612875129e25384e9095524461b486cb2d3d243e1638a0e92172aac8674909843a0a8238dc1a50e352416482930307e64c72482c3ff07f24bb2293c7670a4e148c6d648f79bb2380cc038cce918f4d849ae88f682bf07d40af968f231922f60ba96c0916352fcb69937290cb0ea41d588308a2350d428888ed09de21944d446878d0e231caf648ad80f6234222ad5cb08a92276c0b8ccb1baa1af46ff489b87120c04b0547bb816e56b22f6c62d0bd90aa62a182a88f5b03cc07a8c9a83a307444cf476f838e05c2007c00f13191d7e007899c8e87003c49b470d801e38f2385c00f14591bf6007870a8de3003c54e46d9801e1dba369c00f1df117e600789548b17003c4b841cd801e07322c4c00f1ce515fe007893c8aef003c4a64559801e2472284c00f1229117600788bc85d3003c45842a5801e22b2128c00f113506ee007870c832b003c174415f801e1eea0aec00f0df9056e0078e3282a3003c3d640fd801e1d7a016c00f0bf100a6007889c804b003c2c5401f801e00b200bc0692965003e007857f002e00a40db857708ba18443788743029d005e00b800f1cfa00942ac89430052007c12d825102a203f200fd2a9002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c732951505b6134a157c2af0ed906f60de922e951b5b342694a8b82120ea2543c643123d06d69de81b494b31394996490f87c241fc1f085472d26299ca4a8a588b8317044874a83839606fc9384a8183960714920419f833e38620f3c60503cd29f63258742929f06bcacd894e8f5719f499c42ab85561eaa529ca53254129ee1d98cd685ab1c3c38b82d4837b49940de41e7884222a40f34a77a2ca4734093905294eb02141b1958707411d0e1c38742837b491c0de92988dd70e1c3754a73ac5e2c5a527d6290ed90a86150821e85ab0b545274a718e2a22e2537cb4f2c5e2c42536c4f929451ade2a486b694d7614468145f98a8e5e3c26683e70e1e17e24fdc5470d6e1c544fd870a94c7125453147fd8a8e299c237846d292a134c3fe871714b1299e1f088ca937b04644de4a638e1e0a2a485c90b23fa49240de92a294c35f1411246a3a49e4ac40de92048a1f143c35149cd939a46e233bd45114be4cbc33b933694bf19cc33e933094b705d4b2c9384835b4ef4afc959b035a580cb5a45118aae224c9b0853927fe2fe460985111839067e0cf8e2c94b3187c3354a5589f6281c9e384c894a749ac0df9052942f285c33546a3892a1a8c527d6870049293613b97ca917b0c2c45e4a438cc638a2448c891135128f627d95368e9f1b342fd874e947751eca024a3383061c2a4afc3cb0b52257a518c6fd14d928beaf0870a945b03d46d64a2b8a92576a514d0271979289e66c97a91bc51a2e69797a9191105de52586c30bf20ba42f8868a817302e40bb8992944b4d849ae8a219d1e5a54af64a1d88c2489a50dc1352e912866211841f0b4a0f4a50bc1f90449284e8179253037e49e2508c5391ea9283ea4a84d28ffb15243fe4a0d8236046400f4a099412324c6b686bd1aa12826a328c950d66322a503c4fb2301280e14182f8920b0dd41bf97fe8a2303dc2884213920a084a500c4950d4927fe23789fda92621ba4fdc49528e127dea4984d293db0644164416182c247d24f0c4991985276e329869082070074008810293b30e1c15249d389be4b624e6c1272289272e18b9532938f590cb8749c5947e2f4a4dfd3872c7926d635c8730801714a4005415f86d6292cb1a86c302bd188e32b967f28de188c195985703291be60888cf88ab31be42ac49b38c12556a4d3cb1316aa1b9c5ab48858f2a22124cfc7cf26b526763c08dce933728fc6e742d186e604440a187dd26c2209c41d82d0919f165c360c6c1119e21ca24dc49b2a8d001e00389ca932b001c4e2456d800e15b23cbc0070f2d1e260038788910b001c4424873800e21ca450c00711411e560038794932337d43598dd0931f1774397498d86c65f424c4c0f301ea32ca4c0c6c50d9a0ba24b8c379022225be07a984692af14b426d8a5092ab57046a5495197c222ac6d8494d860e547a4a5c499198124b64a588951259252e3e7922b1b952516141923890630bec4184821a97e31fa15cc0eb05f60a0c15c973b1042236a4a1c1090dba236c601492d9352372a492c2fb308a224a48ec88b26f25d1248ac7db0fba1ffc413982e917b182445e874c854b152c1524913ac6a0a963c186f905491a0e1b3817505061a0a461c31705e9220e28e96812b3121fe30388d08dff51bc32b86f90dfe17e42fd868890fb018c05f88658f9e4d94430c00706be14acb7b813f2a62036401c91f290830e043aa936126ba5d4c416483186c20a0c91c83a68fc70a0c17e96908f730fac24dc01d09351c1619797d089431b7446d43ab95a24f021d3c7db11ea48fcbbc83a58dba042446d43258f9a224c4718f652d6e1552003c3a50a3e14e400383a70fc6154c3a983251126225476f93610f9e04243828a2b022652fc9ff8aaf13b627fc1d4c71511b50e9e00383a50a720ea428f8ae10ea6219444a88c2800f0eac1d285390752147c00383a70fc6154c2508fb5063e3e2c44a84090f9e053c272891b204e2a6a382c0071c9d12d61b59823079616a43b643ab874a147c3f183250756370425a8f9315510eae1d2851f0e4a1f8c00384df1f690ea61d285370a3e0eac1d4875523051bae32e87428bfb17f434944b594fa27341d297a901f61f4443c886089531c1437d802488070dd451f43a5800e2a0c07a8525074a0eac20188750945100e003840310822b3a201c00708062b1c3758a1d070e0d942548abf149e001c375887f143912a600386eb143a2a0c29284a9153e0e941d587b913a603d4251887510fa12d435589f68f730eac25246eb800e1ee454144b58dd60eac1d381150969142624a9654895312a42a487830656142400384030eda2b1a284c007150612a4a0189f714da100c56386a7306a14244e944a9800e1c544fb8701157e1c442018ac7150620c432e84a913a61e8e1b481510ed912a6292835704ee1ae407d87a3095120d613b824a9063001c2a493f7143a2a0c38a881b13ed111e32586228807001c2018a1d06e6111c55f87291505111e0038403143a20c429e8a9f2c2a584c55c899b088e20f43e796f7000e03d45414831800e100c50e852b07520eac3a988351279100e2958753000e0eac1d48403157e246c54f853d10621f6c003891b153e597c44144a9874a0eac07d84a88807001c2018a829107553c4fb484187560ea43aa884090ff5c34009486fac4a53d2430c3a50756) (ReplayFast.packedGroup 6 0x1f3c41b980f2b3236fc3238159058a037456e8d2488bf430c71586cb0aae225448d84b50a36117c1b0830912ee30f222fc51b06fa284405e90c31c561b2c48d84b512ee2b1c55d848708be4ef40d68609061a26aa365ce2b21861c243654dbf8aae224c3aa88372b3208e4416835f0766334a365c3030706146c1d0832d05e604248d2464d8d96155c44a87cf0a3635ec6df8e170a924fdc53e864d03065cca365c6cb0a924fdc53e8c0f0be91b2e28d86cb1c1d303e1b19713062617fc3494b1b8a362c6c607837d142202f455d81ad060e4b52607d70d0aae22549b28c0e9c1735ec6dfc55711264d84bbc8e8f00c6146c1c095991f5616e444a93650f9e6144085897b15b935eec288c1c8d97155c44993612ef23a3c031851b070256647d585b9112a4d943e786cb02162b745514c3d987a34aec288d2a987b146c3e7899f30a238f2607d85114f634ac4228c869637146c1be8a112b3218f45634aa3876630222fac557112a1f3c2fa49cda6ca31e463b95d32c022dfc4cf8c0a8c9b61443264595939a40da2b4c1b7039e075c0ea922f266a414c2ca83f90ad129fe03e811c935707ac9d582128477382c11d90dd04664362465c5d12cdd21be09b94d300111936a5b8b6e8beb0ecca5b8b6c896b430c2fa84b5119635ec28d864d08ee0d94be8886f126b614467a486f87025664329c63d0d1d19362fa90c3096a35ec49a89ab06ca5f44437933b14fe1934329963514961b0c01249ab86ca5f4428d897786fe5664437c63d10de4a84b0e8233279249aa49ac51b1c2e0d94be8855711264d847c9810122ca03d471045f5a18612d44658d7b0a3638bc23b89350a3617d4c28853919ea4e743558ca48beb0d9428d854d06fe566431e869109ca4aa4711823504661ab42fa90f124de03249e44935988230f429b962f181e1aac9ce8bfc90df18f4348961d254217d42dd8aa28d970ecc4bb44b5a186232c6bd851b096a11dc23d8e331b0a30ec29b89a9301e0dfc44a86dd30a23b7c07a87cf19e20424c1088db193d12d6861886f119635ec1b2851b126a26ac25a97d130a2349a25ac51b14fe61441b297d1096a33d468783b7076613cc9478c870146098c365830914b62c6a53fc557112a1f3c28d9851306e38f249ac9350a3620dc1b297d1130a12d46df83652fa2146c41b85571126146c463985114fe4a3a4c2c557112a1f3c28d98511c3924d64c2855711264d841b297d11c4224d425a83b725ed24d62ab88950f9e224c9b097791d1e042c49a486f9196146c720886f08ee11ec4ff8c3a9c3b52dc5cf486f91961534272851b1c8214dc2a9889326ba4d842a395ed0c7a61c44eb8e8f27961b744374935a96e387449a80a91329261661a898515a521be26280bd10dd39066bd88cb1c6638ba71ed4b7174938d61d98c869c6711dc23d8d9a9c5f232c715c54d14b1301e2ab889326ba4d846ea83b32ef248fc1d28c069197430c28d8d7b07c2232c29b85530a16224a465c51b1196383c29c86ab273a302a465c51b1195142e9ae93610a8e532cbbc850b247d275e29b855511264d842a394cb30e25de4285c50b13ad2d5629b851b16aa1552465c36507c20df49da831d017a232a714cc7316fe14e41d549ab93562b4c62d4e23a55208d411990f1302249ba710d6b91825387648c8b749c2f383c3558e118766302a707d851183d382e94e9269046243aa6ead851183135ee28d90c30a9a246ca018d7b09ca5c34996847708f636fec288cf09af7430c0f3d5fb14ce0f84375854927ee246ca0185630d2e034455981e706252b6686195fb0a92500c9fb83e107da299c989856301a2033c93592a120a638748554a5facce614a267c4cf2d61293633f8a5e8dd71bacaef49b186ae2932489c54b12251dbe2ca876e89570e0c255492b89b224aa0afcf9302bd113e206844e8e671ccc56c49499d4e26c22dbc389129116762ce85b6936f077c4db481586a2205266bcd7f08fa370a624cc3308fa3122661c0bd221e4f2a645cd7b08fa36fa487ca3f1b4d1cde51f8d728b9b5a4c48785cd0e6d300e51f8d8a979b111c3d14b5595c2224a5a7c0c5003d2cfeae08d3c95c30e045704b3b9ad2359cae08d4e966b03ccc234b2d869613b61af84ed112927fe1bf854d13fd283e2a38a0e93ff566418e8edf301e18f405e810913fd2b861f0854726c24d740a48147017a0424b4994950c7a5b2c2694aa1863a566405e8aa095bf02f43fe46f18d921bc256ed3710d2a18ce7b28e6b01520294314863311092b6e1db819693ff1b744ff43bb877a0eec44246cfa96e2eda22ec6cf0d8e0ba422e47fd87c241fc3fe4ac7817a11bc9de823b158d2b5606c8994959f0d9cb998acf133d2b4e29c851b0aaa22543e7889326c2246481380a9063228440a3810b13292b46b8086fc959f05d418a4acd97ea22ac6e24ac7a1d64a742378231277a49a2562ca3f1bb92afe5db88ab1a912aee876926b04624a8255cc0f501e6322a55ac367133d28a6a5f8a2895670da4b7f4ab185d2509a2a7c5370a9d2abe5f9862d17ed2ab6b7986cd00492aae272886e95534ef49e4865308dd2a9e1ab946c836b4ef40da978e954708cc9354aa18c7a5a4a54fd2a924de06e491d4a9d86be3b3254dd28324b606fc81b4a998a92500c4b344cf9cca545416d84ce952707249024a91835a)) (q (ReplayFast.packedGroup 6 0x4ffc5138e3c94b3146c2a94a278d5625a24ffc0dd0a720e142a689ff26c24d74c068e8f2ef21d4491f80bd0212092436e8ae1155527fe29c851b0f6f224c2a941f38f6e07cc06e835f1156246c1c285391d9a27fc5f98325301a5d5419e8b9f14230c0ca99432586be146c19249ff86be14e4766889112365eec6ef4969a97e52dc5c9482f82220de459a47bf912622549b087cf27fe52fc64347b783e61edc06e42cb95ca0b2a3dbc9cd1156215c48d851b0a72124c3db85548ad30cbcb0b4493912622549b087cf27fe52fc5c982c5170107ce06e81f3092615a4adc8629af6a0d7c455851b0a720d2cc288ecd112a2e3c3fa8b9e8ad356e429c8568892707cc06e822b095a124c3148895310e0292314cb2d0aad124e2498acd0a6e15a6455835f1d9a2fba249d3a501463d8431697bb1c0907ce06e81f308771524b0641f381ba08ac2568569139a0296bda88ab069602944498895172624ec9b0935d0f9e4d94bbc95ed247e043c08585b915b90296bda95c106be22ac3a9851b0a720d2cc288893112a1f3c9b28f65027a4dc473580a5087603ac07686a70d5218a48c1882f092638e40f987bf174a0e04416463385f6386a2b4c0dd070a273456680cb0cb6585cb4981ed0ea6146c455835f12d22f0c1c087b30ad23eacacc87ff0f9e4d94087810b0b721a6431949cd870a07d4b0b432386ee064419149ab86fa052405e8a672769262e31c8e06930b15249fb8a7d30a625de2d18692926b0444520488d8a920e1c3c195fb0a022b440fc8a748aa314e42a8847b19aa349c079987e8aa314e44c585510222321a441c6c710c30ba43474845a96e02acb95474386ba18e43a994b701561f343e996e5105a2014aa8466381e60424c2345f58a9217d49fb456988ee262a269c16522151246a5f8b8683cf4ebc3c040dd83ce310c06e81e70922313cc2894031821124606e90c303ce134c1c0851118923e6c2ab898b30a21b7444a810918221f3c46d849917fd079e28f90c303ce246c29c856909a6037427a91a514d602f4084838306061c243fe921919ae154465841e7a186037426985690e8614e4c2884f5234a02f40848663092211f44228d031a02079c67448458ffa500c66b44918ad203742a684911a06340456c8a588923430c06e8569108a042426987fd280635fc2ee8553112e1e74084939d1962124446d48459b8a500c67f46638a72154c44a91a509ea030405f936509d61f3c06e88450cc6279c4304663a6ca580427587cf021215a406e90c30cc61c5446d89bb10c1211627580dd14d221823a1cdc330a2500c67e44ed893232b2269c0dd21865c343a18c4f09da147c26944ed8a6e13b46254743a1865c3406e85690a3e14e453586cb8d564e746584663a6ca58043fa8cb08ad3147c86185690a3e27fa2b4c37f0a6e13d4acc8553017a18f4449890d08de0b149de44ed9cae3044355939d17fd134e26998511821134e16286ab0f9a12d6a5f8bfe81bb037428d917d0f65037606e847b096a134c2768b2d18e114461c08aa089db134c06e84b5218613b4b868b2d18f113b626980dd096a11dc28d8381165a2a8461f44d389a6037423d84b50a3613b45968e0730a2500c69244ed89a6037423d8477096a146c1bf848715423662269c0dd08ee12d486184d3123613b428893fd1b41144648d85110a7222445ed4511923611dc28d898d27fa24d2276d0c3096a037423b84d30a360dfc276851115422f12288c98d27fa33cc088865328e513b624380dc89a711dc28d8b2d09a65c3429c8d2b273a1aac66c44d386fe134cb1785370aa622543e7980f0dba0dfc55091a519e6042424c88db1945134e5508d9c890f14dc28d84ed0aa5037626990c31236037428d85390aaa22549b28487096a15a418183830a3614e42aa8895112614441b082832a6631e44cf8e288a23144470844d381ba146c29c8555112a4d9424384b509a615a2326c3e10a1515a628d8d7b12423752269c0dd090e12d486194030a722114355851081bb146c29c855511264d8406e837d1422051c05e810909a61364bb744d3a186037424386cb0c9a152429c851b0aaa224c9b0837d028e042450880bd112a0f844c19693292a198c98984d30e862aec0d7860522fa513c2b496bd2e691b2e29c851b0aaa224c9b0837d028e042456f8a108c9b14e428d855511264d841be81470212284405e87fd0a8e0f84b4994951519121e06e84b5090e430a2facc0f14f9121e36584870a7217d442294030c99211628d8555112a4d9463c8c77111a383c4228b7f18160d8c17d89cc8beb121c28d8e0b0a3614e42aa889326ba48fc36e93612ef2042474780bd0702121c44a88db0f9e2a8c7b285f52e66220c051856701a9121e24386cb89b24cb2243c4870a924fdc2fe8a7c890f2d5428d8b1b0a72155444a86ab26ca1f3c53d8a27108a559465e40dda18612d471580dd090d144628d85390aaa22549b28c0712422a8a243c91b0a3614e42aa8893112a4d849b2848718f2574c9ff8b7f131a307a243c51b0a72155444982c5112a35ec288836108bf0c2472f833524710b161c183032fa20cb4a9940dd88be1b2c8618e2b123612d406e830906c2155c44a851b187a0d8428d88370aae225428d9851130a267c69240dd8a360374c288e3481bb146c1be8a11234a018c2ab889526ca) (q (ReplayFast.packedGroup 6 0x4d741c09851063a57b468980bd0c7a11ec41b83ab182a51345cd43258a36614468b8a9d1a250b2e6f788ab17bd057e064809101a9029606e82cb014a1c140af832523f6224c44a93610f9e19bc3674325ac562eb4a5b87cf112a0dfa0afc51b02be0c948fd8893112a154415f8492864b58ac6af8d5d064a4d8415f96b919bd0296165854d029e14e428d80a523f622543e784f50d9610ec51384aa8d9722543e794b70a3627344b48bf70fea12aa27ac51b08ed029606e85390a3602949ce89390c66331a052c0dd0a72146c052836508765e4cb1384878a3652fca5b8be1171658bc17d8b9a814b14e4115851b139a1b2c2a988950f9e52dc0528be288ef0e046e042cb922e0374165437f9352352a165c51b0a720dfc1658477306e254223bcc310a9e357a165c78d090e146c27a89a90aaa341423b81110596360227ac893112a4d843e796b9297e3e4c63f44878a9a60dc0a7437f8a72146c1bf848709ea240e2a78e0e89eb14e468c89251bed121e28d848723f622543e794bf1b82153c1b68c311cbe302a243cd5f131a240a1bfc78d1376146c2a9889326c24ffc60a851b06fe566431e855311264d849ff84f51a2e121c56349bb8a36154c44988950f9e52fca5b82c51aba2eb464682ff1569245e06e851b0a72245c4eb855311262544b17972f0a9a26ec60a49d78aea1e34c288d14922f14e428d854d273a275c48b89e70a9e30c24f3c51b0d56153c6054917922e357a4ebc53913ae4e74b97854d029e245e35584df1966040448b49d78aea1e342a68c611ab61aac4f087cd1377231cc2d49519c1e153c49cd8511a3124969ff93610649240e6fb88ab17c91e368fd889326c219ba365c9511be515d663b8df50a9f0df46e0451185f6267a1d9c3732ba107ce1a8851f0a720dcc48141199a06147cc2840dda18604640f980dd123614e41d989a91b590ece29c8893112a4d843e793ff0932340c658983706060d8414192391b8d037606e8119070a07cc065851f076614442a7847d0f661f3c9b297fb0c7a4f0c09b95f3177215d444587811b55153e28883810a3e14dc1c2855513ae3ebc9f68893112a18f49b0936504a64ffc53d94e5111615d468045118a3e14dc18198450f6d0ece0f9853701ba2a3408c83b3112626a46d343b3870a4d84c0693ff067a284467e41f38232144428f80dd151a14e4c2883b30a9e11f43658a6b03e633a2365ce470d95153e28f98510a72153c67e43b38232147c06e83b3277e29aa1d9c6ab07650d2e1a593ad09d5153e9ce86ab19590ece1d994031961144606e81190a9e2a3408c878d124a395c67e851f08fa14446744925951a14dc08c80dd127211f428f89bb124a154a4ddc5370232147c9ce8511193124e629b851f273a154c4928cac8f1b0464645851f0a21153e115838113761e3472b855713ce225428f87cf1f5e3b7c18e854f2fb6042c49c478d99fe147c3c649bb8456155c449889526c2611415f87cf2ef23a3c17d810b076626ec5c3851f2fb624e605389948e0b0e14b0b870512712a3688880dc94f74ffc5cb454f979e153c5cb4a718c6235a24fec26b046d27461aa82772fd124fe183979292770e24a1d49398cb65a3c06595f2913f1e243d3486f834a557c7cb473da6ba48fc36e95ed0c7a4d84bbc81091d1e02f44fe850a8233046486146b785fe462a2a8c5391126225444f936110864ffca0881f519ce3394c06832b2729124e3e78d71297e4e541b38c9683e719a409bc0cb2d25046608c81f301ba124c48d81370a720e1428d86b7306e397c2a887bf06f24f0469346b78a36381c9e0889510ae1f3ca5f8cd8826f0e1409b98370aea397c35b936126ba3a3cbbc95ed247e1d4405e81090c7a1b74a7292f08d6f14e428d87cd112652fc9e089a9196d04de29c83850d6e4d84c0693ff067a07d450881368d6f14e428d87cd112652fc9e0885719a5124e08c849301b916de065865b2be5124e29c88571236146c2db81f50aa622548be84928b6f0e14b0b44ab912622549b087cf27fe38f221dc3652f260e140fa8a4b0e7a5c248c681dd0d2507ee31e82a2823314e421d81f301ba0e1428d893b127e04640fd84ab273a61442a98895112e1f3c3ce94b71c7a38745c085490d2e0c1c3c18ae70dba5692255c51b151a52dcc288ba083f714e428d9851026f2e8c1d58d24823314e428d86b70eb20d94a01886f0aa6225444b87cf0f3a52dc4b48bf305060bec08c84ab026e534c004811b2b89046617d828328060d940fd81fd13a248a42db811b02321c5c49c801e93a30bec141838515ea177c39787310dba1a9c9ef88db2cb25dec0d4811913a121be5fa83ab1c091ade29c851b14d2154c44a87cf296e2fdc5c8875b0d6e0ea4538836105060bec03e824910de0b8249fc53901ba0e1428d81f5127e29ec5508553112e1e7455187bf2e12386a551c3850a92297e3c186dd14bd2a8628d8a8d297e6144694888d19052a3629c87cd0f9e4d8444a93ff2782348a53dc0dd127e146cadc8d2a94d314e49ce493f8c6624fc065800e927f14e4723939d19b124ee29c83850a3608ac4ff8893112a4d849ae980d0f9e4ffcbbc923f03ea52fca5b81090dba24ec46d8b9f127e11ec5698b9892772e3c49d847b15a62e224ffc53914b110ee06e843b0a3614e44e689ff14b2224c44a93610f9e) (ReplayFast.packedGroup 6 0x4c0a749bb822613a24d9c7cf0f02374a4bbc0cb118218f4af68dd892d314fcbf74961817a10ac2a38960901315242988759085625a450d80c9101125a62a489638a621d6421589618db6286c1f4880892a3152c492c0cb2ee1202636c952089e320ec27888088b9b13642e6486f871221ba42ed4d705f1155643c84a6896b204c5ea421790ba2f32092c447096a155409240a99fa209a43ac80a5124a085a015c35106ea1d54015883d114602a244fc351113d02a629f83510a520dd401597d7126229e441d80a901b24d844ca8148929707e4b4d47878e161e1a4a2c38b27be4864465878692870d7c35e97a9272e5cda225cbaf127652dc0c986310fa630a44318669026e34cc23c982d0895142637e85088c4f07dcae3461d973a064c60b4429832631a20f8c4290c7e189c0f8861c927702ac5d74159891a12920abc15702b220b2499cdc92f5232fa492cc8f03da0da449d4917a8b60f4a489c64302dd240e0909192911f04848d5439386e209841c940db82ea4e1452d80db111d231e1ba87cd0f9e231c73048b7a7ce1a4a2c5c52f0b15227ea8997a8842302ac10894b6913306ec3c3489785060af2439c5292c7920de9479097087e4a82410d27724f210fc84847f5a58e426c21f92d48fb3169c15e47bf8d6a20523bec4d70e022b02386c70102891be63ec89208d970984b1c84488ca31124ac0832289d31b2ca5f402189d24dda007c51f0042003c06e98510a3e33e467b983101ea370444a83192f3d12d6223858b0ade12d22aacab3037510de07980f5194d008621b854d0922053c010891101ba153417d89d2896b194438644918a3e008400780dd092260c444a87cf0a9e4efc25a44918a721242276d70d004112469ce8ca8886f430c28f80dd001e10dc248828305f60d84c1888950f9e003c91c8dc10632409c6d544918a3e03740078021086e60c444a93650f9e224c9b08dc10a9e536c18c84b5017a10d427694bf027e32bc05184eb274a124221ac659086910de6d98539086d126629b87cd0f9e1f5c9ae889511de57b4bdb85548233611462240218a3e03740078119093260c444a87cf26aa008451644999b6a14dc6d18021135110de4488da2858b0bfc4a24119858a003c28f8499086e11dc08c4437801e147c3558436893311dc6a44437b06222543e7889326c219bca5f8cb0858b037429c800f1b6a147c69f80dd001e10dc6d882c51b6660dcc288cf8858b0b1465486ab06c20c2472f8cf9066a59c40a542c58702126407987cd308e0b1437c4437870258bc9ce8fab1dbe33e41d28ca8864b0c9448c843f086e1df2192c7cd064a1f423cfd3bf185d1dd6a3589331196258a38cc3871cbd1b2e07997408c530d8cb89457586ca583427c93b48a37111cafd8a4b024a25dc0dd443592c222dc564432590f210d2007c1f3001d0c7e32c89b328d65912165c2fb210d003e861800f063e0c9406e82cb0a9a044c1c383ab23aa397c26f43ab86c20484377828305f61ab4bbf42cb863e0c9400782cb04a30d84128876c8597003c06e970d0eea152caed82cb0a720eac5f1862917c1124e06581a52c310c7e192800f01ba0c7c24944ab838a48ea18fc51b0a6a154c44a88770f9e224ca5b831f297e2e22249c54b0202262424995db0a721e7a249c54d0d9511ee1bb89ec864b15d425590c301ba0484192800f070e153472f84df02264752192c00f277e003c28d80dd2e1a61441c38c151a2614e4192847b2782152c48986971a2a0c1c2498b128aa3292cafd844702a213e432893f6895715d406e85510a3612ac29a8553112a1f3cc28849918f512ae28d8cdf09561f349b0814a8aa31c642a8479f8a362964449889526c21f3c9ff88208aa315d428d80dd001e154429a8553112e1f142a798512fea03cc5fc455193fe1e7cb86854d112a1f3c4a5847b070e244c2a8479fae1a1dd629c83248c6718cc0a74575a18615d44ea800e8aeb15d438cd5b9001d15d600780dd0ae91b2e26f916e863f1234813891901ea0c7a363c89f011915d62ba851b1b820c642a7851b0a6a154c44a87cf297e409c600457593fe146c44a88970f9e1e7425583632fa214e41c589e10aea152c52f45758a365c344a58a9d297e3312255d4bf1919124e44b879d11321e7c2ef8ae32d3a1cba007c1f3001d10e63c9887286ff2f8c4488bd2863f128c18f8438842b11047f240a584d20852007c0a50a9a0dfc007814e890f03d46aa400f81ba146c29c84870aa6224c9b0854d001e124c255847b0f7e215c2a8c4df265912aeaa78d268927146c4818486801f146c29c84870aa622543e794bf296e4d94255822b0aa22484249800f1b820c648138bda801f146c2a9889326c21dd400745518c663352255c51b0a72121c2a988950f9e12ac6e08319204e316a255c51b0a9d121e29c851b1be24f041d58893112a2f949b087cf26ca4ffca5f89211a32331c6fb83830c660bec141983718ca15d41be8edf021235e417985d50e3215cc36388bb16ae1844ac5437f814a03742a6814f0a3611dc29b837f095614dc28d855311262254c2282bf0f9e0b1424344ab8a6e146c255847b278220dc449889526c21f3cc389779297e250a255c51b0956317a27ad5ed04ea5e52255c5370aa64694c07889502121b743e788db1295124e66c863318f10dfe28d85531126)))) (q (q (ReplayFast.packedGroup 6 0xdac28d89cd1496293c356918d067a0b4c16a8c0518d2188c2aa42d581520dac52586ad07060e848c6833d2bf6140427d837d0c6e332c65a853f0c3a03d45208cbf02120b5231bc0a914960dac52786ad231a0cf4afd85170c4615545428de68c4702a41c1836b07421ab4afd85170a0213ec52582d5021213a216aca910d260be42d182d48aab03cc353810109be53a4896916d0dca2d444998dc906ae1f4471f881d038a0a7a169c0a9029e292c35395fb0a2e0dac28d8ccf1c0231b42aa8dd906ae03cca5f84a505a61f342779361135515d68989367225d15566368a851bd5146e054814f0a36004a25ac0cb0aee094a1d5c0f306ae606409e81630f9a5e5c11042d39bb236f46cb8a29076e15543e841fd9a361dcc67d8c17162a190c13185df0d0e0b4c21e928b26ce4a320f8c0b72a4102a605481f1024b0da49f940a983e202a40fe812517aa1aac5ce80f507563e4c5f443ab82220de44098a4117ba14fc10b8bec824b07c47c981fd17aa07f405481f1175e04942018bec824b2fa40928217173a12d45ee41fd83e23e4c0f8814f07561f3435581fd0e7a134e3b996ef0242595c26f871d23a507f60f8814f01521aac0fe82170dc107f60f8814f0d560484b2b84df03fa348438e978923a507f605481f1029e1aacb2b857509a60eac0fe837706b61f34c4593611f72372230ec3810dca28da269cc6918da305c10b8c5d1026314a151c65b054505ae0f78355108a0844747863702d60eee06080bf11090d9630e8d20805358a419580288653286c36c4029ab5a1164014878283e30ca40f88b9d02222e344e78bd48653053cc1f81f10c460ca41b284d30776333a374d4b52ef1134e0f8814f0c460ca41b2983f0776376408889ce86cb04041b29813123660ec088812109a60d6c3e444d381e643e40b28b4705362d42194c6230152053c0f8983f06520eec2698cce86530404c1f8575130a0444090835b07561f243d082770e5e03cc0f783771d160ca2311c0a9029e60fc0f88cfb19021ba468380f7020252dc05587cd26c2188c690866f1a221c149b08e8f017a14fc6838cfb182e2b8467788b7076e44a483a823100362aa488f46e9b07e33eca5b87d110f2347464083551a0e1ba40cb8adb062638fc1da8cef0106182ca5484248f9332d450f8cbe8e5f31a441a8c528dd303cc08083551a3a341c35c97a90496054471f913d0fa2090c04184e5103a182ca94829e89a737647008d2101ee04444e887c9025907c605491110152053c1b2983f0d5a60ec0f88b8d16ee2bb45e5852901e652fc54287cd0fa22f743e2940317da14fc570881f177d07c61b286ad307e19b40f88b07180a32ac0f7825b06b652dc10888450fa21f1443c98530d4e040465a80f5103e5c749bf912a83e360dc0f8810109a6096c634815118a507c61b286ad307e60dc5ad8aff167a07c41be80f30f9a1f44b7a887916a2500c5af853f15c22cbc56d8b4689a703cc269442987024d849ae8e8f2ef202f4084961f2d4621ba128c54714410086079812d004213a2054c0a904a237f45f384291a365ae44d987da8897395c6fc4429885202a41288dfd1c9e35845f389b3074d10a60548e4f002635821d2c113311509460548be706b6374cc4581110226346ca018de484872c1c13b8b1484330bec141956b0c225bf42e388b883fb341c1ad988a833331b4690819116bd008601087c082a31ae407d97a927425792054c0a902a206647c9819917da14fc1c08e4f175e2fa4bae838305060beca9988d503fa5f5457685df17aa03d452083a50e5d07f61c18be905060beca9988d52e5e2f745bb86432bde51cc47d81090fc2236c74786dd017a1ff44c78bbe8333393c0098bae82a3053c4e68199070a397c0a78199139a02a421498270dd205440fe8d1d2d721f6c3f087cf11f61e04b6a89771bcd07f629f972f1cae344406588c11a0e18f4bac878082a30544b5c87db0f9e395ca5b8db882a30e141b28cfb1a3a18c41ad94b701565cbc3e687d304a23444c06850b100a09a40f6833d03fa0f9c10c8b1502a2058ca294199939a02a421481992e9a14c4121844b07775ae41dd87da848731b40c98dbc833310a43ac86e9033214c43e5853f1a3a305cb97825f03de190c688896104851f2eb5c87e111f6395caf78c688dd302a421486e19a4204441ad988b1bb1187641a8dd88927305c602894118d106660cc8e570897187467d4429829e1aac4e643bb8f9e0eae3c094b71b4909461ad8631296e21143e681ed301907c6a5b8b3c8153393c4e680a9175e0e1c5ea80f503e22e741bc811104a22f742a487830dba5e8a128c11106f25b220f8c91105f6500c26f8bdd0756044c8d84199885236e2054c0a904a22732054c0a91c9e066461481f112a235020f8ce4f19c20de4a5b87cd26c2112c7dc8d568333393c0548ce1033207344048d630926355a0ccce4f0326350206fc52102220de4520812d033213bc3e087c30dc21ba49b081f110ee050c25180bf0182037c1dd41998a4204441bc8a41025a13bc3e087c30f964d8441181f110ee23740a182cd059e128cb1680bf018209f40cc83ba8927204c6a640a9939a02a417d8696815302a47278951101230a46ab837d1f721f6c3e787811a9902a67278d410c62393c49d835b296e064c3e98c29100a124c0548b22939b) (ReplayFast.packedGroup 6 0x5b0c82e464b85220374249851f0d12124624886810c951a260e381cb2476546482e461d8522187406e468781a62062325cb6514e62d8231bc62f1ec1188e36c80088c3b032c63e43d78d460f5c3bb86a28bfb5e7c44a45f588020fdc98a4587ac8e4fd406a45758e7e0aea255c4ab2551155e2ab8a812de1155e9588a93205514c6b758a83309e4ac21a2c253049e17141a24513aad6594a288c54d09be4d2a255c4ab20b91286024949a827b0d6c28f813c879f0f3c93544918aae22543e7851f0921124e1b0893e8923124407a8a6f1695124609e835b15e22b9cb178af4875707d41b38512875315cc2b7872281bb03741aa814a86ff1d6c2a594f886ab147c2a742b9944a224a06ec14b2186037415c837d0a72079c28f83612e1a003c1bf83091cbe0cd41aa923928250dfe1be85390a3e154c44988950f9e4d941aa8f6526e2028c4c895ad14490d5676f81091bee61447d584a11a2d0ae60a590c301ba0dfc1d485390756003c1aa851f0d560ae21aac51f06fa15341c38719063a02f44e082fb060e5b1c2a586db29260d521d4d823001d0dfe86180dd0a72003cc1f837f0a720ea41d5c92d1bdd0ea628f85390aa622543e7936509d6267215cca871271037686183a902960df41d580dd307e147c2a38539063a154c76f80bd1126042463e8a250876124429c851f0aa622543e798510571124618484908573134c1b088912dee0ae468743ab9236152471b93f7153229f42fe837d0a9a147c27283aa8753052c1b083a901ba151c29c897f017a09ec46086db0a3e18f41f38553123e225424980b7142d0ea61be853101ba151c28f891b0a72153418e85531dbe02f444a8109118231f49b283a909ca144429c9851112239ac5cc862f1a1114c606e8547307e147c48d837d0a9a0c7476f80bd0212230463e83a909ca13dc288c0b7279e28ba27bc5390a3e154c44a87cf30a234343c08ba289db126409e4491ade6151c46086db09220ba21d5c50107560c7223ec47d22b512764558baa88d710ac4f186570a960324235887f0d1112462fd9649097e1d3a11ec1ef04b608f2191c80d06450d2eb79870109ee163c3258aad004a17ec3a343278c5e0d7448942c58a3e0df429c8edf063a154c03180bf112a4d94445886484f7151c4b14279816e4fa2128c5472bf9079ec1f84ec8297052c29c81e70aea30220f3c14b092260fc0a581f317f5052e0f390c30612003c13c827b04a2052c28e85390aa6614444982c526c230543378c1e829731e40a58c63112647ea128c00f04f20c9c28e85390aa60b1412843278a720d2a128c5390aa66144449936126ba094460f427b83ce430cb86800f04f21c64184827b0a3a14e42a98327058b22541b082c4864f14e428e8553112a0d844cf832684f714e413d434b861209ee63c827b02974d840a58c1d07061272193c51d0a7261442a98b6f1832500444a41e7a186079c007983f064e31d429c889118ad0c9e007983f06c25c3428f853930a2154c449889526c24d743e79365064e0e0c14182fb247254cc63c4327983e30744bd8e8f2ef257b491f8f652dee4dc4735809b021e042c30d86df0dc600e4358888483cf079c8614241aff65a0c18e41e783ce003c28f853906c261442a985871836225431d8c7483cf0c9c0f386ab0a3e614430e8c1c83cf003c29881f10a72079c1c1828305f6147c2a98893112a54cc3e78b7f0f02316a0f3c5390a3e61442a9824103ce304a193c00f0b0e14e41b0832730a2154c44a834b0bea144430ed5c1182517d629c83270aa622543e7985118b2307481383191b823b7c5458c62869714e41938553112a1f3cc28836106960a0c17d923918b21e045be458786c24fca13dc89304f50c9e28e8326869730745b7834b1831141e2838d788aeb2244600424196fe2decb178b6e8337066c1204555ab8232da2a8c58711be206228dc6cd0e1514062a696e889271f3c9b2849309a7378c3c08bf68927147c1af88910ece2f6c3178dde889728fc65b443b816e2224c3043ab846249ba1aad26f0462616a193c51918b109ee4d48c5884f314c4ba6422f822224540a18231045e576211ac0b7132505ae29f875506fa07bc1aa94b70f9a4d849ae882d2ef23a3c13a827b04f2042417986dd0ef6191c322823502d50846b3d9532827f0d542948211064e6062052c0a52cea04fa1b2c37327ba20ec41e9361029221f40a342d586e62472169c32d2a850abebf6904a83fb01fc08f40df824e457a054c0a93046037a0bbc0b32b19037e0bb80a9029e037c0fa8e1b070a5c2206fc1771f2605dc169814f055e02a40fe970101be220c52542af815207f4b80836b0d2e0e1c44685512d8e5b6c15784df05aa242c5ad8b4710262d4216ac4df12162c520fec175060e55a206fc0df182e346c68e8d071a422c5432182630bbe07f407a92b70aea015448b40df81be1f2c22540df9c0237f46368acb1b7a376407a80de85a705dc0ffc6ab029d05de054814f02ee10ec00941778152053c0ff963502ee004a0ffc0a9029e0b4c4e681ff05aa30146408ccf196a5c6407a81110a7e290216ac0a9149607fcbf082d509265c6405482d509a61d54afd851706d60d9413b83aa86cb0d5c27c84fb1a0e622c08489f7140d0b561b28e0083ff57ec27c836b149e292c2fa8697070e07fa169c0a9029e)) (q (ReplayFast.packedGroup 6 0x13542a0908b0572003c6a980f5055e359426a916e858b03d41be97a28573003c6b282af09aa0ae41f08aa52ede125c0689439083d0ae60078d471aca0abc26a94ad2a0a1a7a157cd531aba0a9608980f52dea0c64c45429581ea1494246853d0649086ea53945c83e732543f18b28835f1e7c6b8419b801e359429688a9076a351c1f683cd285e4f9c0258223176a02ac8568fe508024bbca1790a4832b14bc2af41178c0e18042fb860d09b626bc0cd81af29d60a9459584fb06da0e1c4958295043606540f982af022e33940c8812123310abe0908e1f19ba337c13dc0f50483044cc3a41f3832a086c30686010c0e136ca7584fb052a2cac4d785f7033606bc13084fb12561804152836d0a2e09040f98d1706a256fa0f9c353072220f49b281f284830984b3141f3b0be5ecc3b2419584361834300860709b653ac27d8295054a0e1c59589af0bee066c0d789570a8a065458681f3162d06564958601054a0e1c3068121032a09045904195822206548ca865d13061dfc8da80bd0dba08cc1684241822a46c210dc60d0c02181c26d94eb09f60a5449582a5070e2cac0cd89af04822c0c57c8af715fa14f410d4241925604842fb860d035e090413d4295854a0cd47618741028a1a94385427b983a30346098c1506a60e92120c195130603440889195234206fc7fe41958c02065492a421b86a60eca0f3c3512e41066e0cd81e683e72c3c5888b1912424e5cb8741e7871a53120cdc5592c0903e62d38e1281df0cac47940c18f36082c1069082815b118c913409d8f2e21b2029c52b06a61d4ca0897d7102a014c41d883d0d5e1aec312862d100e055c3e796f701de03e414a882d013a02b43d887890f16228406082650c82066a0e0c5c50d11052eb6b977881f70abc07d932307fa4be207dc4012cb503c60788b4d0d6a2c12078c6b30d722c2a06ec5430a290366317862d1751003e0e080dd001e03c42f78a6903e614dc06c889101e2079c65940f183e614dc0a58a6901ba036444897bb196e14dc448835f0a3e29a406e822b09da126407880ed1eca160c47184eb171103660f980d90a3e03ea06cc51f03e611dc29b800f14d203741158cc504362e2c06c89a9196507ce53482c50a721ac41628a6901ba003c66c821b17260d6c28f855301ea32f20a5ca690296147c0078a6903e60e0423b82411919052e16281f3192d03ee1c08241001d037606e8a690295037606e80fb04f6003c29c88910a3a11dc3678cb30a8e28943db427b81f6037429c889106be147416286a3197903ee07d827b01ba079c00785390d3a29a466282b9197509ee28f80dd06aa09ec3d987cf297e2a1c669427b801e037413d851f131211f45438cc088fb147c1ab855281f703741aa82c508fa153466c80fb1bc51536007827b84f602f44bf447d858a331c07d8dd0857326a42a382b8863b283426642c5a1860b144a8800e858b0b14c1f800e858b0374534814b0a3e0b1448d831d0a9e14e44488cb2863b153c66242c5801e5c3418e847d058a32e429c8890858b57044e182c488fb1554668431d8a3e1534669854f06fa331418e80bd020232ec63e80f51946139423e46cf86b21474351c0f30aa519662e582f4820f034408340a586ae02ac31880a48bdf032c4974535865a5f62151c65b0546032cbd04029805217ba10dc0b7130d079e4cc821b0a3a079c2a7814b086b1964347421b83ce1a744cc81130382147c0f998510a9e086c64a8c85029602f421a41e7933214d40f381c10d461ac64488cbc8d47147423b41e79332070435181e70f1a3362351c999038207cc3c68c968d3b003cc1f90c286ef2414618837719cd08d6bf882348d2f1a741464551836e1542344c3892c1108661b08218847b0ddc11e46858a4a5c1a284c5730a110a4e11a82928c570dcc31543ab81660eaa128c0c904a1199e29c89688c4f052c60240dd85220372057c0af0c4d148e27c8a548a33148c712445588aa48ba07dc3570a3203ec2a945fd8bfa1a1410690888bfb48cc50592a48aa714e42fe85528c9718e4538463bb08a238a31ac62f1b8d18ce9df8b7c8c570e041be8c3088d75854235413d821224c206cc89326c25de444a87cf0a3e0d6c09e97db014e03642c1d3610eaa0e040ab85828b0f161c54b461d83de1d0a08bcd5d022e33922e8caaf17a1161e3aa88a28b075de44ca8e8e8a2353642e896ac89ef40dcbce921289a71b3c6a441c1801e153414880dd0382053c1b381f5070a386c05b9769054107060e0800e887306ac50141c1a186134c0e0829101ba14e428e8553112a0d8442b82910c7614e428e8553112a4d943e7889330a21d4c1c2835f11223d9473593711a162e6405186350c561aa421c8d0f2b5a583221cd35d26c20e04c0697792bda48fc0f6810b0b72228c21c882c89a760fc26989d509ed134ec1f829101ba144417d85390a3e154c4498895308a1f3c2694511b07e13da0e0c54d029e0a4406e8857038113b628e835f09d912469b185828383003c14880dd0a9a18cc2a6814f052203744a884910e3a14442a684df0242475414880dd30b6124c06595f30cce18740e09345282e161c2d2845901a612aa30ec113134d124614880dd12a21242280d2a1245e0714829449185220374249854d0c3a13942808617268a192c2b7851f092207060e081cb24de) (q (ReplayFast.packedGroup 6 0x8bc1cc480386a617644988803107922e629797228e9b135cb79870d0e021d343a585a30e151a8695a86a12561228e131825f0a71228651f8796911318b444443a5815217e214dcbdf17ae17bc14d82432b9a2fc413d838106fa2fcc9df8b7885370d5c14d84d717be0e945eb429b97ae5ea43e6936111422f7c14d866f173e26bc5f948a19492601c5f8458387026102278c4d502750e66088839909e26232076c55902ca1a72053c88b1ec217a447180a701da160a44ec78113421f3244ad1b32282049c81a4635810622fc35f45d18ba222543188634912b262c6e148939c1a3a7a448c34100060ad2401c4e72b210b9e13b86bd27350a6613b80f30531089e1b3834910060b9c0598226911b18b42f4488986be24842f48f6111c600e49b08157028e2b540a4488390025212440ca4d0cee19e4340934c8e2f116c131847c8d47125c31684a287c71844a0b83e2844f0cb41134489880a0edc3b9444b87fa122221cc3890e2e10e2121c24319220dcc2254243829a1a8a007c00f0485066600781988153003c054487f801e227243dc00f11ed21de00789de845b003c1164489801e1222438c00f308521be00796568027003c0094865801e609a42fc00f2c9d211600797729047003c72d481f801e344240ac00f13e5204e007895a901b003c5614809801e2dda3fec00f18d5120600784808fc7003c6fd47cb801e2af23e4c00f1bfd1f1e0078dba8f8b003c6dc47c3801e305a3e0c00f19011ede0078cfa8f67003c67747b1801e34723cfc00f1a3d1e6e0078d208f2f003c6c1478d801e36923c5c00f1a0d1e260078d4c8eef003c6294773801e375a3b2c00f1bb11d3e0078bdc8e87003c6c6473d801e3792397c00f1bd11c760078dea8e23003c69946e5801e3582370c00f1ac51b7e0078b8c8d9f003c65546bb801e32d2358c00f197d1abe0078c8e8d47003c664469d801e332a344c00f199919960078cce8c4b003c5ce45f9801e2faa2fbc00f179517be0078be68bc7003c5ea4559801e2fa22aac00f1245154e0078b508a9f003c583454d801e2bfa29cc00f15d914de0078b148a3f003c5ae451d801e2d7a279c00f168d13be0078b3c89db003c5ac44eb801e2cba258c00f16b51216007848488ff003c23f44a3801e311a24cc00f18b9125e0078c6688fb003c634447b801e36da23bc00f1ba5118e0078d1a88b7003c6fc4405801e36521d9c00f1bf90c960078dbc863b003c70142d1801e3802162c00f18d90afe0078bec855f003c6cb4295801e291a10dc00f1aed07ce0078d928393003c64e41af801e30e20cdc00f177d04ee29f8870825b14fc1b981112eee4ffc18d9762825704ac0e381c91c3104ae71681c51e5503fe08089bd09c103266a9819b0a4a03d41578d3901921f043e6881f297e04ec5948c9501464fa2064c00f025a35c46b280c90256357426b8d6d01fe35a472b8ce50a7e066c9ae82bf29ba30ba0cdc00f055e34e46b280c90256357426b8d6d01fe35a42ee812d1ae2354c5da853f1cae03d43c08ce50f9a1f449ae87c50f3a537440f89b503e630ba07fc12d1ae20e0407f8b291aa60abc69c852501ea04b46b8853f126a33940cd81af0f9a52fc3c08c95176a0a0c17e843b1176351c3538b32835f04b46b8935d035d081e29690c8835f194caf6419b9aa6149407a812d1ae221d443d93610fae3a3c09d80bd0146035404981ae81ff003c6b280c9025635746a982af1a72149407a812d1ae2135c6b6808b103e38fc3e087c306ae59b49b087cf192a10ec09d8d4701460edc29f977901fe04240cd412d8f3e003c6b2812b1aba354c07a85252806339408884e9058a04b4c458c950dba1f043e1831b2cda531441187cf066e11ec48c8b2901464e120d7c00f1aca04ac6ae9457040d04ae089853d055e34e40d787db0fba21dc3e288810436354c246852501ea128c1f9812a843712c42468d52835f19bc49381ae8193086c0648d52843702d40898d5c8193003c6b28543016a357407a821b05a2529c0648ea308560a546a342d1801e02d46b280f50436150c6ae82d11d8a3b1c8818ec9052a351c296842b08b6145407186d885a3003c07a8d650a863574a2e811f1d4a3a8475180e7052a53f46a340c9a94e0324881807f08d9086e8e2821b22b5081e6a382af079a0b4469c8d53076e081c5da80ab213d0b466a982af1a720edc6b4847925ed081e1578d47079a003c6b280b509ae0abc69c8d53076e03d416880af040d0b460808a090daa4542103c00f1aca135c6b68d3901fe51bc6b8853f070224d46728a0d0506066c594938505fa0cdc179419b8116178c09987c10f8e4d8442f8149080a02f41ea8a0e81ff57849f48f3b0d2502d60cd80b501fe1a7c6a340ff801e02d46b2819b27a502d66a980f5055e34e4292819b0146034c48c80fb0f9a1f443e2887901fe02d4058820709165cc4251915b07fa3fda103c00f1aca15049e58d7105a2081c67242d18e2a0c7207fcd53014624643e888790f9a4d8407a85251a8e13cc1db84792076452c2518d69011652b4026848b09de2ca407f93ff0bfe008c67285f90175066e6a9800f1aca15041578d3901ea48dc0cd803f064a0b421aad4570f1d0c96069942f00a21144a708a1b0b4a50e48b3915b08023fda168c5fd04462ed215cc7110cc90abe0078d65055e) (ReplayFast.packedGroup 6 0x582171c52b064e21f2113c75f044d0b3629f8930827f1ff42fc87c70a3e096c0b2813e85870d7c4fa41e5b03a26c20b0c149029e02a43cf81610d1209dc08883792e1a0c74b5c89410fba1f2441382c9031e0794b8d851e83cb0c3430481e502c65e620b0c0a90f3e0b3428f8161064202a408883790a7e5ae43f088fb05c61b7437386f50f921cbc1848f1b05850b8eb40877a82c302a4171830902c20c86b86831c82c302a40b042f38e261dca171c0a90f3e0b3428f836102225e4cb8987fd063a5ae43ee882708921b9c3e4860705850b361b080a90f3e04441bc83071c6e0e8418e83372d721f6c3ee87cf104e0b8c3e486e701521e7c166831b204e1dca171c0a90c120b8c2fc951f01a64e12171c0a9127d0b0e2d88404841b199472b869c838f0c740b0c79f1cae1f220a4c8dd02c205240e3846282c3090c0b0814e840b0e1c2a495e70f0618f436e865082c30d8446e814908c610d4184837906be05843ed96b91f720ecc48d873c82c3237429593650ece1f3c7b2814908c60de43a9923904ea1ffc1028ab50bdd05260b0824302920cbc3724149841a0ecc29f8021092e0df40b088dd0486198c0a4420d91ba05842958021092e090c1d6845b12362a1439e4161829e05841b0808501521ab4106877508b505861d9883111b9052646e875301520b8c121835905860e0c042820d092e116cbd5837d15121f341d9816126c24d7429f8709029213d417942c391ba090c16186e485c711cc46e832105c6116a190c4730dca0c8446e83b305fe090c522847686430c843728473860610d622d83ad81520832197c8dd05870b0c23b432191ba0d4cb3294030e790b8e37283730e5211da106c7e32b8211da0e3cab708ed06a60f08616830b44fc2fa8911208903c607883ad16cd0306088811319f102160a680218c761c1435581850d3a008435580850dba0304332923f11ea4d94ab286ba830b03040108977010a1b7491f88f50f9e5eac01041618766090c0c2873c8183030401080a9010a1b7435587030e2a05844b5843509da14ac0e381a92505071e12189bb0e79058621a808505ba1e4438180c10d560b7405484ed02c2237c1eb861708362a7a0d4c2690dbe15649c586b50bbe552a0d3c5590c5e116a060c301070a03041d041858a56160a060c32f0f49008605480c10a3e1aac34480850dba5f5418e87150e5e044c01040c181521aac3448085036e03cc06081a70f2217e4aa0952d2a6a061472a830310fd069e00181a905ba1cac0c285f906c607d41714185836e0804a96953528d206140e39073041a449a060c6ab01521a24079808501820b740d385f902ca1da20d3c08505ba06a41b181f5043e1d7c17180d308e63c62060c0a9018217e41b180c383ea1cb2060c6ab01521a240b280c3120247dc06980c081871aac05486890606030c3e44085829a1aac009814d06420c0c054856906021aac3448f4901e60c741c096f50e5e069c04280a90d1202a43e4851f0bf2030e0a88772810b0e7c1c281f5010a030c9c741a78236069a3fdd2ab0ce24ab232dc52f015116c604583ae810b07d41b1875f010a16c20b0c5312a5a04c60b0900f037204c231dc6ab002515a63b0832106061aac08086d5029a21fc2b486bb01e645e22b4c3030d561d8443f86d5020203d48bc43ad8ec203c45a586bd1611069e19083030d56069c063885c8643196c355814d015215a419083ad2af61b7a1d6c68912c20eb4a7f8664864315a40a680a90cb61aacabd8320875b18ec735432191360e241d687e310e214acbd598190f9a09d4190936105e63ee4084873d2ef223c41d943ad81e6226c3fd97ab0f9a1f5c477888b308a0eb415f47fb8a3e17e413487fb30dd25ee18e8977af6a0b422b4c3890ad20e824b4c0c12ec9196e355865b029a004a4b1d473057d2586344862f04850376296842b01b918e631c896115e62d0a4b0c62f0c5a2baa31cc47b15de18e45b141c7a4fe4b6c0e381cb241e012481a495b8a3e14e445584ee89db147c29c854f30c613b24abc3a70f9e24fe3c0877290bb0e2442e493baf521dca39bc7371a5924e62de9510919b03cc1214763860e0ad235fc7631a6d18d631a86bf119a410249accf11a6a36141b781e68ec71d8c69d493383e60abc37387b292470abc0cd837b124524beae086ba925b03d435d492b887a452a491c82d06c659f248fc7550ea60c720b0c161249d03861a780e1072924663e7922b0bc522d617e88b48eef11f4ae087768db702dc36d80d52196103421d48fda4561f5c477835f2b8254c46a2488986be23f444445f38a86135c0ca402b8be600aa48bc37103cd21f632195ef28e655bc43e88f4911314fc3aa888887c70f8c30b42419a5e308407a837d0481205e6a888171a8924568ec9061024e45d2489d2d312264b8433d92dc92274b4c489867525b509061208d30922719c4969491187ea41520ddc1bb05e1205e316881691870e2c0dd8a031185225e1b3889691330e2c44c490f8dde5222485cd4505de36a2482c4bf08123a0247ec53f2ab123de7f88ff507f63fe2479cb1f164e570406448e991fe372a170c2e12bb911ee23d88e9029a350a474c8e91b860dd448748e99b4e23a4a01881b19f923a647f8dae8d0b559c35988e910f21a1246ec0a90fc523561ba88fc8043008427384e8917f))))) (q (q (q (ReplayFast.packedGroup 6 0x43c1c7812900520dcc39b4029824a014cc118029086a0dcc0978b7117fa30d4135889e825f0dcc0148265025e079c64d412f805209941b9838d0732079c147824b28063602094c10f01ea35cc3d68125824a014a087c351005210d408783a316e20dcc1328397107a1f3c37680f51775043e02995bb021d014e014813900a6397447788430bb1014e09c852b025e0e340148435021e30cc1b98a3504ca4f74ad387df06ca0ae441e86a70a7a014c4a58d752e66326428481830afe04a209cc029086a30fc13282cc825f0d440978371005209941cb883d0f9e043c73690271b1104be21a810f0ef230fa094c0290cda0b22014c029025e10d40878139027a30ec094812f005204e409e8d85021e26bc1258351143d04f621a810f135e4dd41a8961503ce56fc6c04139825e10d409e8138805304bc21a813d005204e662089171b1500a60f2812f021e0dcc59584e128060d441258391107a1f3c1a78447042e118c3d694b702720e7c051802927e50d3e1c7893483cb07cc0978435027a07947188c411b42362c1b88518859b271c6c441e583e604bc21a8c3b1b320dc428c8d84825f10d40f2812f03e60b3461d8d9906e20974130835317820dd459842cd9c6207cc21a813d188236841b8825d04c20d4c5e38b370f7e116c652412f886a04f4166812f18820984b888b36825f043c16681e5086a26bc1a8824b025e30fc61a8ab7143e2ff41a78c36825f043c4d7824b059a0d44392825d0dfe04bc5dd8ab7143e2e145de834f89ae0d2a166c1e51b320d4c6c2810f027a366c4d7824b086a30ec50f81299b1e135c09441e5886a04f4087834f059a573461d8d9b048609744d78bc13046092c0f28838869f10d409e810f2b760d3c1258473178e097462044739656500c270434f886a118c1a7825d0e2630d2231c10f2b760d443898bba86eb0dd422dc36f02ea39dc1254435a77e0e32201c7cf107a50421c6c13d06e6300a1bacd990f7e327a1b7c2fd0d0504f609e810f2b760dd41c7840317764ea43b58736827b0dbc1a9853f021e0e342a09777049610d40f984d70e120d2409e84cc886b0dd451f8a3900710dbe1ba8a3f1b11043e054840506a610d43cb836f021e0abc054840514560dcc39481f286df092c1b788a0821f02a42028353021e10d6b328742821f14fc054840506ea0d4c14a839512622354bb5883b107a042c087863d0b724d843e793651d1e02f44608add04350f369a493450e4e4d2a182d72f1a6107ce0f98305029a34da182c2ef1b0d06ae12986910356268c30a40a5814a053469740a58a4a0294182814d18422a142f98d30860b573418240a5ab9a0294182c14d1911029629297a90f9a4d84add814d059a34d46968ba7014a2c749df8d3b0cde5de4b5c8d3102120c14125439f99325ea46b9438d87020d4451f96651b0104be5e08bc3059a2f1201cc35306ea0e5441d935d2bda14fc9b0956d126220f49b287cf2dee39ac9b88f650b2e1aa401c812f021e042c04d86e30c3622121a4c4fb0a050c6e47b831b229210048a6431b87fe0ff48ae42d594ae02a2166c68f059a02a2167c0f312590b3685e86c30d920ba20dad0bd015104a64d7824b06e208ac2a28b2b06a20b3412e826504c236645988bc10ea60444117827504ee090c185817506ce0ad411180eb1b0a02cc094827b2e62020c6c781b52b610b36595945f135e0dc4164c1e7071e24d46c485ed1ae5079635381e5306a14a46b942b986e60d4c16482b9072d0b2616a883d0f9e4d947b28e5d0146515c5dc42b985aa09b4574826516e20d4c6c8824b05721c6c7238bc685730ae441e85d885730dcc1a993651cba59944cb8d748497092c66d8373147e33aa125c14d0f65092666d8e571a6d052e69b8d2f2b8234e2091c2b921ae4f94c048122825b1a049a740e186ea0382091c38d05b601f49e482b921ae4f94096818501f65a94262947b1d4e048c1e694c91c11048e0918fa8825b04240c782db21ae092403e838d2982052cb52812d19ea092c185830d194a254c69d424b84960c1c69d89f11b15092e6cf8cf5194a09dc1258d8a825b0e7c1c082cd063604b4bbc87dd104e0b3c16486e704ee3282096c3072ef21f7441382cf025a1afa18dd7790fb61f3c1a4855e859b0e042f9830b061a0b3466d8cf30a7e24da166d80b063609dc1668c88873f0abc3d9839f10ca5de449987dd0616209caf581c8869314bc22d414b85b601f41c694c10492435c0c7810906921b7421a814b19e9116e675922b19e510d6167882b104e1f8441f83792ef2051c27388b1194a0c1ca088d3a873f0abc3d9853f2c824ffa1c6d0d70bae175428843498212047407384c90a66150415787b310ca4ffc3ee8827059e0b24499827703920c24096871085730b6c03e81d52e9e518c86b87f92189092686b82db00fa15241a482b9108e09221a4c54900fa06d4073811c8493092416d807d21ae15241c682e528f6047407383490ac61e121a4c75b071a4df409a8023029e1d6c06a80dd01750b962a482db070e0c1c45382b928b1092686b84350a920b6c1c388a70eb601f41cf88eb0f06092432f82e50dfa0d24a3d8e48886b435c16d83110a9201f408e80e72c2606d21d9d28325aa1a0496f43ad85060e0c28343598d461ff2165c36105950cbe34a861b0de6233a190c66d131a) (ReplayFast.packedGroup 6 0xdb410685490d4e157c1a4851728e21f7c006825d08f24a8212ecdab139e32ba0a0c35f0ea605044454237a46e0292117d27924fe19ec93e420d841a08ae48d814e841b1c0426b820d135e1524291855e841b1c0426b834b04ae0cd4195870d2de608ac10681170b8a184c36687d884570c2c3a6420d8a361d1a014c029041a08acadc8236841b044410689f118a90836106814905821514014896706a204441bc82610d960e4c0c886dd10763bcc0a28807050218f4ada420d805204444f88b4880534efc1a8814906f20b0401495bf03ce372c62a8a430e1a1df410683990cba51eca028243155a2a3a014c351029204441bc82c11036315410681ab1bba1d4c014822f048609d4185836702ea0ad40758a3b308e14f43be8dca846f0de49df8b7918aa2c0413381e6841b0444106825d13e22f5a106c14906a20de4adf81e717ae372c11b84d728be11ea0e7c0f3022213a4273987e80df01bc071c2d12f6a1992037c53f00de1ec4bda87c080df20bc106401f80ae16b41e9800300ae3a9c91b801f0b5a134406a840900de073c04089490db20a5407184652991038e07180e704910a5614a80c5910219dc14c87fa803f000c2d6805712923a9c0379237039e22a414e82a1081213440408467018a007c0718248854314b4234868d1226052214ec8a90006015c7539237081201bc0e78949053a039c23480dd0d1a0524440927a853b015c0408b4e853319dc33a867b25650a56346949902910a3e2ae80ac84b302b41f5417fab4248ba049c06d02fd023e049808f003d092e62f8c7315ae30aa00ec015003a0262124c97d236103ee07d8425001909068d1822da38a19e48e8421b919a2ae413685aa842f003430b80fa84271fd421b420588f200320f9c6350019079607a8dda83b7044c6ac41cd91d2353a0e4cb5311fe2c920d7cd5906325bd20d5c65b2b79066e4f5800c832f003418d88d11ce906161be8b3482b319b400981b7070e19b41b08e5f0d560e843d8837902220564adc871708fa5b1c0c88ef123260484af385490c7a1e0c36e8449104a20a43e7880b1eca08fc05181ed054105661c38e5f0d56156413493bf0f6204440db838708fa5b1c0c88205120505460e28538800311fc43b886900023c320a5d7b50ff904f628b852b0a5257ec3e34139925e1a72097c0f301ea2e22094c3730539049636a85ab01e2450a045c08b0019043e21181850019029621082130019014e1db800c805309dc1b9834d117d008629f86432bde15f412f88f910162562006c02900421c440298d3b014a34c4087825706560cd4b098c21135e163c38084d71a5e003469c835f204e1f5c477865728be1df469a8a511a5a28ec03b894303265cdc08e8c89174e1a9c1468a330579043e0108029001a052a052c0290042014c69d810f071602940068d392cfe34d449088ab11c62e9c9b095b9124e3082087c0a5095a0084014800d1a72014c69d824b2a9e1f6c3e794b7174e56e412040a5804200a469680290042003469c835f1a5e409c3e69361004200a438880531a761514493892518410036006802900421c4469781251912043c05281f2824b00a401093b90e21043e014802100a634ec41a81590496500c698400d8052008438880531a760034297837f039a122c0f98d2f094a4ee464440bfa76e0402029c0290042014c125837b017e34c437a8a371a5d02fe08780bf03e5043e01080291a5e14fc029824b021e25c469c410f804200a42f98710817f00a401080530e4a0922029c0290042014c0a5805303e600840148305005200843888d2f017e608c44e8ba6817f008401487111a5e14bc02981f3140a34b408795bd174e0d6c3c087cd0fa24d8443c97791d1e018c08580bd024a308405f8129191205440cb8e3f077a1b1a094c45d11710496010802926c23a3c05e87110a5e56f45d3805303e614fc2148b1d0356054432a864f0b163222087c029004234b43888541021e34bc07a85250a5e014c69a8125174e0d6c3c0819309661f3461086dd26ba142c1c480cb2bda13049da863d04b20cb41b489ca824b00841b581da821f00a401081950e21014e01080290e22014c69c95cd0d161f349b09779021219bc698870909ae2b02029c02100520e0429f871100a634c438484d7158204244b78d2e80a700a4010827b1a5d00860a68021021e1f6c09286ab04965ae402941258042072407981250ea65eacbda85e90f9a1f440f9881d025204bc1258303039203ccc3b8201228a484cb889534825f00840e481250ea65eac3e697b503e603cc2f487d1103a04a42958357053227e410584eb061a4a0a094c357033626341b1824b04ee0a640b1892304420c7c0f69553035d04960548404821f1f3c09281c901e65eacc1084050a52043a092c0210cda0d843558161024a117c0f9412580421aac1258e5700a50086010824b06f20444054840502920a5409282af05c6395c29f81af03e62cd41c28e5f03910496010824b06f202a42028387024a095c3a1827b0f2d04961c380a9080a07ccbda81c906c20e84010824b022202a420281f32f6a0724094947b024a0c1c172948909d6185c2984129a3720c1c116861723b1049609084e323a9008605484050a56052414a8021035e0df417182af28061d0cc208fb910920722087d83f0435014eb8682ae8053)) (q (ReplayFast.packedGroup 6 0x93c1ffc5e52f710b0e15d824f0ec2181410285a70c5e19fc1c9845d06e60b0a1c9c39317510aee1278605040a169c2d185ff029a0aec42f836304425ed436783072cb10aee2f480eb01e61b3c18382ba849f181410283ff049e02a43e3424f829a093a1ffc24f0c0a1694301814d08b2034c2728216849f181410285a70b4a093c05480c90f8e1164c3090c906e6028c2fc8517137e5d12127c605040a16942d1824f08fe081c85e837308c5093e2d282070c0a08142d385a30cfe11fc135826507263f24bdc81ab019e034c62681f5049e075c1ff447fa17a032223cc3df0b86405415e925c87f70fec47944779a96032435e8c8c88e7044466f4465812e5e02231c1e71b55116e157845a88bf016c046445d967e032222dd167024e473a22acf8f055e3e9a225cff905923fca224d155052e4c42223c449088e0c34182903288934af48178319259d111e81682af258110d681b92c7061a4b52214cbb1164a353c1ad837a884b472418691be8843136c20f44078e8a15d2202c0cb2931100620082b5059a4102200d049061a4bb21d6c3ad2622414415e92f487ff4b4481a830d25850ff691795d7008640e21d6c3ad25d60b3481f43ad861a0eb21fdc8ff16a50fe66b483f79ace353c3428d5887eb1fd423d43f397562eb43428bb281b3032406c8bb10c5e192c23d43f181e603d465d43cd886e14341e5856f079a0fc445b88cc87e30814829812705ca473499697f926250f76992930f2ff2471a1e6d3e7086e22dc466820526690a56856934108824c8a10ad04b042a415a10bd2ff265a0c3482e40e181c207fc2ae92d881c3196c0ff852d0aba038417f82fd07ba085c03a957f29e2034c99692ff24764aa4858916f060a082421f934512ca0a5444b4217842e19b482e932d25fe09749a340e183fe500c2ae814d0a5a196c27c84fb27ce0f2c2d6895f0f1e1434acf85a9021e0bfc17e80e103864ec4acb40e181c20f3416f872081c32d045b38b6915e2038459343efa60a110484f43eda5124a5c186902487bb13e427d944309910f6e35797b50dc108ae3bb87fc81df044407780f50f1503be08880a907b221bc33682770bd218bc312862d0f6e02dc07798612cf21a9c40a8367219a060c11287c303f20b8c3cd854904561bf43c343d982221e7a1dbc5e501b505b6a8f8f771c3605d40db866d04020a44054879f0ffa04440b688a507620c720b6c60f22fe3ff401a816d01190a761428a7e84ef02a4167827710fe040436a917884ef02a41678277053a1a243e0922b0f9a4d841db96b90d62002c43d429d859e02a413b98070f3e0d5c50f90270e5e1f3400593612d720c7213bc1490ee61e2c35d852b0bd209dc14e862d0c5e058c3c698610bc50f1636a82cf020245aa096c67f02590a061c38e5f05010f0612d83c087870caca6a43c182ca48121dec67f04b90eee2a0936119863a3a092c101024902b605688ac87730a1c3628512876f553c3e043ada08e0ad4828423783d207ac4698236829711f40a586268753054c2de80650c361fcc3f8856d10a90e8e4358352863f019c1cb831e8127170c049439f810a053a1ccc305245d0e5ea1183528727504441e87cf2e1e2f221c8c7490752594a1c7c11119c5092e1258c6e871b4d8449e432191ce0f0209fc13f0d110ace258851d1cae14da101c857131a0e3445e8e5f061205341908363066e55f4314898d2ad2253c07793fd0566028c069838f072214741018f648723022c818438f8a6e1edc509808b0bc210f482b438d9cbe053418483352d0a4ff426e837fade621821b8d77906e10dee0458e3e86f3135452441f18a5a07c213fc35b2bed09f62e79784847b08f413e827f07750ddeaf7851c864f02a43b985e30eca14ac19343759c96204c43e82be86e31c7449382c486d7359c12189791bd90d961b38224811b0fb4046435387da12021a7c3ed07890d361f683c286970fb41ee433387da0f6a18fc3ed07b10c6e1f6847e801b101c00640898112003218cc3ff00190c361fe800c860b0fec00642e787720032043c08700190b961fc800c859b0fdc00642c987ea003215ec3f300190ae61f8800c856b0fbc00642af88020032150c5dd00190a761ab979a80030fd4000429985f60eb214ac741110506ee1c581ba85035c34009426186c21d8a12ec03708950196032893881f3172c07c4257afe60dda115c5810a1108361998890831b4ee405440b59bda356c5f08df50dee2f841d18db080ef1bbca2a40298016344c0148d58801708ac26b89af041a152438081010abe2b04296947b2c2a09849fd800b08f623348ad892b22d1002e11582810a92135c2af852d04c21c0456089af00ee0474011825d001a51ec9fd8517041a04040058257066e0cacb09891b016a08940c680d3086e03ec23c874125a9063611280d313ca03ea05ac0bb154e063414a826504be02d455c8bab17062e5406c82e6852b0a54135845508f2308a14acb7516e618cc4a18b6c850308ac26b8b2a84bb08ac38084d7022e1d1c78d89af041a246c560947b061e4fec04b93a2801708ac26b89af041a246c3be800b14762ae48b7400b84c21bc4115825709ae5854a2f836d041a0974121800b08f509861158257066a1c3426b89af041a246c380874b0e8e28043858603061d097611582570e02135c3be810928be) (q (ReplayFast.packedGroup 6 0x38ca56977b2bc21b4440081b10d3504f617d838305060d9c09e41799c9e02a40bc42119c9e02a404281798652032209ece39091e12dc45a88010d3659bc46d40e3a80a0bec1c1828306ce38e4165848f116a5cec40089290d3502e61ed80a9010a052c1be891f0172038c18e40b981520d8c05c86d5027902e605480b7087655f405c815f0eba0b9c08089bc827b02a4042814b027a0844344869d2e5e1ac4531868f0c7a0ba4ab795ed017a23d4b9984a102f210d2108c38306ae52fc3e6936126ba3a3caf680bd047218f423782110602399448643db9c9e02a41ed80c884a310ac79c84532356151c1288a1b0239114e437888e8893418c99c82cd263d110e54d82b2886b5f0434943978f8e5ed43e24333872e0cca212ce5719b90ffe454822287fb17f434f839287df0f7432c860e87bb185c0028618878f115471343c5870222221e1c53f105d0ede1b98491028d0eb618383b684b7096c2a743a98f8611f472b82c4873715343e186272e360b120aec1f902ba549a1bdc2c52f321f0a1a1c4890f8d0ca63c495c10dc109ee1c0827a85cf21fc26f83c4852f5c340a7428f8a6e1c4c2794273857e14740b28664807709cc23489b701a61164111869f25f642bc2fe923321de17dc04d85a1029a00ec5e48ba906a20dea139d32525f60ad498b420fa602221c997420588a60ca20d3c68d018a05220a8c035038a0232044c20902a10196032808926360ad49974089860a0ae49874065a6024ba416492f2809b497c94790e3260e01344628064800b001404492d482671114082c20f072503f60829286815b069c3e4406980860f1a02fc3c32f250136339861b046616f43244005851e075c0f080890b4e16943028603036e48bc1fe8069026601342cd87e5281a017c05681b70c0618142d2808903c2075c14785a7245e01a400281330b460eb41fe804d0b361f94a06805f0fda213415e915501fa167202fd03924ba4b9402f94c308f104ce0348005011207842d2947d026640e48a48127237504ce03483d5000a0224302856f015a04cc06fc0df07b904ce04481d700d251f405680050b4e07842d283fd245e0a3c2d186050c0616340db859b04161fb442680fd078e138425f8133093e0812099d121220217048b140ad80d200142d3808903c248bc14785a3209e41447fa820b052e127c07e88e480d307842d28605042d0036977904b057a4c2a002c0050b4e022491781b7051e07842d283fd0c0a01342cd87e5281a180c00684e0809b09cc979400d895a075c0f080890b4a18140069043202a01b423c400d895a181404481e10b4a075c0438479262500163028603299a169486486030c0a013401f800d0009013625e94c6801b169c044922f051e16942d185ff06620d0c7e88f590ee20884105884501fa05341c940058b4e02240f085a507fa48bc14781d70c0a180c0db80ad058611c411d8431001a51f400292f300d246ea006d26724d219cc4d64005a8fa00348e38fff000a1092006c3d501d6176c026800d08ea04ca026c06921d24cdc4b685bd0fe647b43f790a71dd6013476c406980d2082c729933a851f078404485a50c0a180c9438f23252e3c9408294cd058602242d281e10c0a4a5c7919287020a180c0db85a7240a168c94f858d03ae491ca668f25051e02b486e929b07fa08ec94e8253075203f462542c3943a1382147c5a50c0a022494b8603299a4322102c1272395041681182bd252103f607e83070b462a5408280892672111431680c906e6168c54a88c9019103f604485a30c0603f4054887f267903f62d38089245e0414302805303c216942d180fd04e60eb43168631051e0404102428f997606ac5c4420588920a5c15e8ff481fb168c1028089020a181402981d703c217fc301856f051e110c222862d0c6203f423480cf073503f606a814d02020c444de80fd0586094c11d90bd18b103f6084811b01fa13a45c442c38ae215bcafa84bf10ba4854335428f87aa078482783dd024e04048af4205840a093e2d181b4840b0224302856f040a07841278273a61e0af4827424f91a25e1408191c701be413a102c105040a110c222862d01920dccbeb420581121814301830102420534271886f238904162ff860500a60b9c0eb80890b4e06dc0828445245e08149508abb135908160658c5506fa4a84105859b0fd220444648272820b4ce4044c5a50bfe1814082824f08f6022421e828f03c20812147c43d040a034c3fa40898c0a1694044828f03c2100215dc0d3042d0a3e30285a501120a3c0ec8400851f04142ff824f08f6169c2d2828f03c5022608285ff049e11ec2d28089051f034c1f740898c0a16942d38105208202240db828f251e4c1491190e3135a08c421a81d724bd0a3e2ff85a5020a093c23d828f019e1a7a147c605115a04142ff824f08f6052401f85a5019e4464147424f8b4a17fc0828207029108161869062820b18142d385a50b4617fc301824f020a1164c3080a3040a3d84317867f034e178c35984e5254d081608285a5040d04161278605040a180c15d81050c5e19fc5e797b9014614ac1af82c31a8a5a34b1e42c38c060aec3028205029a1f12082c6030c0a081415d824f020a0ffc5e74105840a1f140a68205020a351215dc2bb049e181410282c308c60e4c1028761256a09ac22e44638586) (ReplayFast.packedGroup 6 0x10c1b1822103ea553410c80128087003c02f85cb0c2216942c6806d01f202a403b9205256a4a3c422804308660d3495083a3109501de02f85cb029e003c07c808928b218442d281490152228c04f8219034201dc42280ef23b501de0548459014601dc7b083d923b501de007814900ee19fc280409f81520c4c042814a8113003c0a4928325c619fc96a406d8c2e0014307405f829e017c007816100da02241b180d3013e087c19b83a0813f022402f8567013e0cdc72f409f811201b41b180d30449017e036808901a65ee4068805f001e0f8a02fc05f013e01b4452814e813f017c04481df03c200140368083001e052404f814f06c6034c061816b01de036c0a3409f82ba053c1b1809e80bf022404b81e1000a003c054860f0b8a056402f81c103fe052c06882aa82b300140078089012e183c2e2857903c228c42718159038e06c40dd4159801e05244378121048101b6044800f0292056409c806d000a078404b860f0af217140e7805f146221bc09084e30459017e0a780d100be0aac1d441cf801e052495a92b70ce24a82036c08902b24fd400786170826106403681cf240901b609c808902b2078c09084ad001e185c20993f50292228c007814900da19fc1e7807680db49cc98f92430372170c0369445294a0d2a0f1c08902b2003c30b841902724fd40f19867001e02a442281fb233646240dc895a83f7003c077814883c702240ac800f0c2e106c20c84130272052405481e3108a03bc8d341e394da28f4265886f2345073e947924f256a4a841389294838f003c00281e1012e0fba0e0c089001e00140f080970c1e0f740e041398272053a0acc00f02b218ec0a74159829e02240ac81e1000a4fd4068805f13b2040c0e386a730d9071e0b581032cf203ac38f41b1851255120a3c245028d05660ac800f029e4a0c0b0c303061209da0acc14f0e4a02249fa800f029202a445181610ce601dc13485f91012056404280ef12c505860a7816110b2002c437812123b505860078149114606c413482bf101202140778160836302a428f854d0a3a07ec53240898112053a0b0c1fb28e5051e00781490cca0ec4313411b801e052405481608113022408d819082870df40a381432ef214cc05e86db0649061600781490aaa06142a64191801e397c009411b801e052419a832b073a0e141c38383153605ac08d8191058a1f0c40488d92d710646007814906ea058c0a981e3030b0b8c28e416b801e052405483d902c30c741d887fc8237003c54d814902c2058c0f19733023615320b0ca9b02c2153416287c32b625e643134161801e2a6c0a48013247256c408dc8f506ed0226007808902360e141c3838302ca110c0f1816302c256c400941658152071a0b0c00f02920dd41d44139801e18ea08dc089001e0e841b080128113003c1ce8089036e04c42d394172db604e431d811a8273003c0db85a70c2215eca0b80a9068a4e6406788e708b221146be411b875206dc007814904c6493c95b8643033102261ce800f0172040c18382fb05665b6c2d380771ec2418c92192b501465ee40444103801e004a05cc0a90a3e02a418083070f3e073c34440778152147c00781490c5a18bc27798610a7101ce00780a906b101be0399380801f053cb86868f00de06c405c866d0c7a046c03b816110de040c184800f07360df40b281390d625c6c40f41398a7604e459a87c08273064409c41658cca199c59a4139a88e5d6a007c5370a3a003ca248552820701bc08d80770172040c10183611cbe0cd409c85fb0772218209cc0b900de05ac1c841038172040c1b183a1066e29843494103817219b403b8161042206c4acd863d0272154203bc06f023606c405c8383131a5f4418186ab0472040c3de81090dde01dc21a818504b61ce40b2425b836202e405485510a3e154c2a6854f0a562a120c2c1b1015217e440486df0cce06120b2d27b017202a412d80f3221a09cc0b283810cce611c28f425b836202e412d862682070e0cbe8830304721c1c355938130ca0bb40818947049108e6196853511960bc208dc1b1017201bc11c83832fa20c0c384832d0a6a0bc408d9380847318f403780b90d2617ec2f8823902720d8c530833d066e188428783a1095200943a086a4827302e4a968138847301bc34985fb06fd04e63368161036202e41088139057e1894b8d86de827308e431387c1064604e211cc3c102ca0dea108c5370a3a0f0c2a741b181720e7c2db41798bce22bc435848482d7260403741398cca5ae43e040b9ae2201be14b806f01720b44336813902c1038e1838e1480df14fc05c866d02c201bc14880e30f961ec4b5c811112e21f6c3f0947326ca23ec9b88e6b065e48fa09fc6470c8a1b02071c66d02c2395cae0878a817302a405c8297029e038c09f831d12ae0e9209fc14f01c60bec1b0828324720e9c14b813d85a204e6ae0876481c70a5c054814f010a052c1be83830172038c09c813d02f220341d287c702d60c0409f417981520e5cbda861d0ab104f61be80a9063a0afc30e83248273038c054829712f602a417380e30152151c43f80a9144a0b3c3e696791275038e05481390d1102e614b80b9050602a4108817907060bec071817506de22ecc308465063a1dcc35383432a6621d4b8e40e3815204f4a53875f05f60e0c14183670532)))) (q (q (ReplayFast.packedGroup 6 0x3f9c80b90011fee08c4103948502da127c0898c50840f06dc0ee90091c8a3baa101d14b2076049c8de41a1833200320cac11d001a172407088d12f0a529cafa4185823a06840a680d501c2542a0a6c11d01a2003407088ac823b4d1497f83052659038607081950bf6061439d814d00fe21841468a63023906162fd80c3013e1d2c0c286fb01a22ac20cac203004a172430a85a705760652101d2d903c2085a070c0c302b217243538733004a027c0a6810928de080c30486d501c2081c064835f168a622c24384251aa1081ea37814d021227c40ac8207075e020c10b42079006378a101d48525b107fe2e2806c83f73f94804879920a907d68e082b5239907c60418a77055e24520f7c025018a094c3bf82ab0495078e129823b2ac64a1a0e9c65b017d073e05c829a838f4a1c94582c9250906c60d8915c83834a4415c9286837701ec12c41b1a2aa0ae48a441ad887e27ba0d3c0d10271068604284570a0a027a0ccc0d102bd0036006819920760ad48224199801a0b3418692e6832b088c1fe4163a6ba57b431e81628323030c07788b6831f07a400f81ea830b4b3495f830d206105b6994905b061a4bf20b5c1ab06d25d7a007c207001d05a6210800e82cf0c84007416586f2003a0b1c3bb001d05860f8800e816b02d4007415fa172003a0aec349001d0566524800e829f50c4007414d9582003a06ec0dd001d052e278800e829317cc0074117822e003a0a3c195001d05161aa800e8287051400741419cda003a09ec2a9001d04e6470800e823753ac00741039e22003a07ccb2b001d03cea4c800e81df422c00740eda8be003a071d457001d036ea03800e818f512c00740c38a82003a05cc4d7001d02be26a800e815b150c00740a989b6003a053c545001d027e2af800e8113157400740858a5a003a03bc6a1025a1eac99a40738ab6003a02fc00f0a8615dc2c4869680b3034c07d4043880a003a012c14d001d0086109914080270f8420e400f829e040c0a786ab00b20084007814901de05ac012801306e1009602f8021001e05243ed87e126ca23ec49084a32bde0c92009c059004205ac009800f029203bc02183ad030a00940d69779058a0664044404380be0084009800f029201cc3168142804b01640108013004a042403b811b030a027c55a87db06e2010caee86870109010e021801306ce0a0c506978b2b19021600980850302003c084802102362ad43ed8185004a0484aee88192ef20344a4485cd0279027e02c802100ee042408d8185004a003c0a4830905f60ea413186a080ef010c0098367004a05d44a68307050a023a02cc0590d5604842a4947b00ee0e1c00980250f06130c263810f01a6522420e86eb0b5a088a02cc6ab001e052407791cd23561a0402c408984c6464a042c223002501de0098025129a034c9f4405f80260d9c05b805f270a0cdc0a783070741017e0a7805f0e32008403b837d07020b1203bc0130876017c1848013016e00840af8077010a05ac08d81090531021633380210026003c0a48ab511ea1f6c7dc871d29ba126203bc02518fa0f8426c80d10845017e007805f0d560084b578013004a05240b580ef07520614131853107ae09448d5845301a20604533948880bf1aac009854b00be0084b5780250a62034436d405f8152147c1af828e80b300948ec4043815e004a010c14f1c360c1c00995b9001e053c42b8149010a03bc1c281f5004a0084063970b2ea2400c8d591d903960aca010c013029e0e140fa875f14e9004e012800f0292004c0548845018a18f4010839f12a203bc4b1862f00b1004e021800f00be0084065807701aa053c1cf8165070a004c1af8e6b0bd2124c47180f52d8a07b43b288410f1501de051839f1ec2059202fc02100ee053a02cd4730639010e01080250cd2069a010c0a9004208ac0108059004a003c0a480a90086017caf487c880bf016400781491116238c40380431c96059c0b481530c5e0d6c012837d028256ac2f4863f0c8203ac11e95e902c6053c01080ed05961ec2021c14f00420164054805f0f92022425880eb01e6010c34e405f80b2053c02f800f029218bcbda95c10bd203ac35d804309e5017e007814900b2097c0a78021004a02a428f80b900be0a8427292a280bf0164012809703d2063c054837d001e052412f81ef004a069c31e8773047e59ac3c04021829e01640078149015200843fe862f00be0b141ae800f029218bc053405f81521ff41c38e5f1d0e189a010c28100b20d6c0078149004218bc2f480f5064d00860078149015205ac18e811b07060c0c08980210e121cba02cc80906fa204c05485f9001e052443e82bf015217e402c87db1f721d3c00585592b82178a02cc0a9123217e2021c00f02920df40a08e4b04ea058c1304025801e009409c8276804b053c09c805f0086074c0ec81d70b96003c0a48361053a009470d93c900b205b406d80e301462692012c05f0086074c09c81d706c20a74007814901de4684021800500be172c0e9836103ae030c15b8287004a596404f80eb001e052409c80ef015202b42f4862f108a19cc216870b12c5030e04f80eb0d4e59e4056c3a506b604e405482f30f3d027e02f804303a6075c38f4089801e02a43e480ad0bd1010e007814f0c76010c0a7805f2a9a01de1c281908087017c00780f9029e) (q (ReplayFast.packedGroup 6 0x2a40de40e5a27644dc15a9138805b040c05481f3017202a4068890f2a8a04d407380e5011201cc08180a9028a00b40de4145811201cc08180a9033a00b6016861f08dd040e054814502d614349f3959f0f1e0f34081416b828a02a40b581a7011505ae0548190828b051405c80a9106600fc0ca4145817202a441981452a8e3b94079414581520514008936f29021d220a2c0b9015220cc469844f246e53ec48285d30022538407185732d4e037ca53873502d6065419c8723016e3a4c235814482d70d0419d8564829f07d48e14145919a0fc4317812e825b45247fa82bd22a9047606180af013d040e0b6810322ae0b348ae410382da040c157915480df50bc22880cf029d0126024951d0116019626081448093012405284c12f0a09f403f88d30ade0194037945d03fa1bbc0cb80e5023a3b2c181818b13b6086c80285aa823b15e42b780ad1132234c40c89db0b5605ac0628b6316922d9413d8b5280df01240c380a480cb0124c4c80a48093070448780b9098212ec04481bd121e0074b719489067e01240688185036216aca0180c31df60114237861f00de444486697cf0f4618e4032406f88de0124917811d008a01bc096949f28b61b5c03281770c7104b6336812d266907060429489008a4f420dec1c1056a0c1498e419da5ee067499a41b1837a161416c4185830a06c2100c1fd02420a24af8408b8406022c10082cd20c1080e99a931305ca414a100c2c90115070697b80fda5da0b24981405d80ba03f208ec1c10239071e3fa83928383071c15a8305252504162208104824b01d4092419d85724c4a096d0ab15761e62092d50b2a8e1a42078c0210802001601084e1097e0404044802528fa0014a3e8594800b17240368317062200140eb82d3276a1b54531886080bb017415a830d2041017680f82cd2509016e03a8a1d2a8d010627080218152008401380970836010402d80db062e08bc33e867f259d016e36a805b00ba19ec33e929e80bb4abc33f933280b700940788317141209b41174041804e105c20d80970152034c0128459062e1a4c1fa4027804202bc0548027004a010412188cd039a14941ab84e9297e38fc02e81db0fa21f3c40e883d06d65f2435c829f038a00d2020c041205619fc829404182020094020867d0cfe4cd48b2840f04364c4c0db92d500c2077401a922e80830094054984d254206dc33d92b1082a0014941928f1dee166421e89c9249d00d601a859b0fce0542013c02700820084054802502025fc43498317082a103c02d913b257a4b24019859900c204941a6884f0f5e02340bf8293086d0496080913b0fea5f0c0bf85aa80b71a4cbf881010cda097489b92bb1572018402d87f52f8616ac0e2920680b700cc336831b10da1ebc0468267086e08d409740278cda0084054802502025fc43498317082a3fbc817802720590106080866d004201047f6912b04ba44a420a8692808319b401080a92fe21a4c20a804100b60974012831724f1016e93b8025062d0106811901f004f10f42cc80410ac1008695a8101004202bc0548025004e0494bf886ef062e2252013c05b004a45dc99c92e30436233410080270259016e010805b20c645dc09391da80b74b8c05781210582033c012802101520c5c16d9063036e45dc87a92730066016c22f8231033904960e0802101525fc421a831730d204920e0c1c10356036c0e997f1256a45dc100cab9119a09ac09741c18356036c32d802101520c5c0e99855228261a42d540218152105c04b80d3004a116418b8101004106b6340826e81bf112483180df061a4ce206fcfd101be07040d680e3001e01440fd9481268107ee007842b010a489c0ca41c19f763d9c2d286d2835b4c1441981ad01be0f9c0e097f90f1e4f9c8b8812723ad07069f39340835b037c81e905f034316941e581918b4a592c07140dfa0c60abc0c881ad01be20cc7e881a081bf0abc1ea8fd10972037c7cc80dc81bf1e3c1e5856f01bd06b61579324834712e406e41a19f32065607180dd00a253842b9856f0f71064615792f28097012ca044185830a0b241829146830b455c15a914c82db112c7fa4155882e01ea08ec1c12531040e17282c91fe9022e98e82af2091021e3378d6e80770c5c5018314803700ec00d807b8a1a034c071403b803600ec06a803f00a250bca709481027203cc2b983c701ba126c22880ad07d2081201dc01b0076040c087403b8076409482580cf003611a482c8679010e234c456807a810f00ec812904b08d2416433c80cf02aa038c10a847a80f7405c91b823303f500ee043807b0076006c08e808b00f605560c8801a823b006c0c88145003501ee01d801b010e0abc08e807b028b5e1437784fe80f7033c03d8009003613140a285a50da603749f34145819e01ec004846925464d0c7d4867901ba0a5423d411d810e033c00d814508b6040e07693e6811701ec45683eb08b615bc1e840878116021c067803b08d2006c94b90a5264e040c93183472649040e0a295f502464b3201dd319059a4cb200dc01b042e0344878401b823a006c10b932d017a040c07680d30d3e00ecc3d847a829b168410481ac81c3042c0aa87950fee04440d1401b8036034c0c281a0803703b40a6811d0cda00341f680d5032a172407088d12f0a234c151801b294e08041248203061a) (ReplayFast.packedGroup 6 0x1a62d0843f090a21a49d987ef00d247ac07a81b729e2441a066d1c3029e0b249f191d8800303a48e080f1083610448ec91c301ce000421f907d2356208c06690be81e303a48d5900323820ef48ed40ef81de46aa02ac0550e4103be33f91da81d3105c80191cd0812470c20a91d901d210cc20491c300c210548ec85b506664732074c8a923221d5c073c67b23b5029e053875b10a2016c3bf40e5805a006c04b860d01c902ee08980ba81cb03ec0c7810e81c7030c05780ee81bf465c09391208127024ca58406f80de00b49fe801a81b759741b9966881774eec3748d6e816f07344f8988b01ea06ba040c01b00bf00b42704059822611ca021c35f06a20322017c07527b5007e09c80852fb900560db80150856038c06980b702ce04c200ac1b701b6020400a81350c4500560db80db002a02049ed8e650856021400f80431c121b6400d86610792017a00fc1b701b6020400a93db0bae037c017801f1cca10ac042840901ca489c05d4015836e036c04280df0bae00bc9e88059036e036c2eb80df005e007c07380150906155a073c1b7010a4f4406d80810db10396095819f240a072c4ae402f81da00bc00740df836e036c2eb808501be003c2d2811b005a484206fc1b7003e13dc04280db01024f6c9e8804501d2016200fc0db003e003a06dc139036604f206cc1e1062d02fe1b9813b0035003620f800c8177234c09c824d027902862e4806c812b00b424a84e080df138400d405d844601ba029c105213e0ad48514041a6724c7c15a9304800b001432d818d00a6010408d400580ba196c9da8331031a1d64029811d02b2074c04a805b000902569f381f301a6084c072405d8356196c04a93b506560cb40c6824f01b6014c18b83110c1607840ee81d701be006c9f386d7017e1384078870f245e0be4a3e805d025a082c097409580a6171403682d500ff0634010406f92d2071a029c053005a006c01286070c1a3e4c0da81010e82451410d928280a7014c016801b004a181c08b863d00de617c016815d00a6006c30381170c7a0dcc1a89665072a20ec41e935d26ca57b42e894710a4e37da037c0d901920d7c2958e6b02de23b43d084d280a700b400d80250c0e045c30685c50c7a06ac03f8053012a19ac1f081f900de028c05080c90c5602cc3e68f6481674d849ae8fb92bda357a050c37301420d44b3288c91b6502861b980a0812b00b400d80250c02183404a87410e760574059830f051615da059c02d012a057439d8741003601fc02986010c1a0bfcb2a94e5096902c66ef8a3f1ad5025601692d880ff00b400d8607022e183404a80d30b8a088c081856701e619aa01ac4ab006a48ea037c0d504460d942348ced02d1014e0168169143202cc1ff405180a202bc90b805280a300b4028841509c1014e057806e80a30094028802d031a1a4c2ab807707f5008e01286ef004650143498077039a03d48b2907722ea44d47fd917704ba00c40bd915300ca4562011c02d09c21bbc01180a52d7a014405b8188804700b4270800302421bbc204807f101e07f401180e7001e02ec3ea836702ea087411382e105d60224056802d0a2a119c230868d03dd014603780af0042044402883d3018e02c4228940502420bf40f481eb041a01f49eb885301ce014a088c17d05fa0482037c02d09c2130403780a480cb1024032410781122872081c223219a5f02079c1f906c903062e597b90c2902e6990933f059a41a2054c02d028d0136989931d060a4bb200bc5b30bce509400b402d809a00b43a28692809b00b43a280a9017200fc060804d01e64cd47d1905306324bdc0ca883281e700fc07980c51066065471d82af1f8903ce1868124818b41041579302809b00b43a280a90172113c03a8077009a034cabf847b044620dc0e781070416082485b40c1805a02a43a2808b02aa0122016c02d0206003a029c0730a29013603a954701a203ca024c1bd033900b60268143009a02a40818447015202e401688d300920bd4029804d0182044403a95470189044608981111a25050e0168103015202e40a14053809a02a405c802d0206014a0a1c2f7088d0496182906080a70494223404d815202e40168145009300b405480b90112012419d8200809302a401680ad28fe50cca3e8049017209f440784670a2a109c026968f015200b4a3e8049036e53ec05c827d028651fcbfc88d3020615bc2d784b50476031462a8c7318be11ec24680530a421d5429d81e321c249748f684fc809b05ac054802d28fa012405c827d2d1e06dc469810301a6031423d816d041e10f4026416d860a0134982416b815200b4a3e8049017208da060c0a9017200b4060814591a2542ca538594818303040548119a39a0c148ec40c1820646b2016c103015200b40a781450e7200b408180a9017205ac060811903e6020c0b682f506a24b149288e3f058e34120b6c0a9020602e40f981d1077e101c4c480e482331ce4081816c818302e4089816b028a1ce439f802d01520304b2f85350eda0d440c280531b6a5c3c3e688c7023106166d18dcf0bd64b52060c0c100a60444682416da58a12bc95d416b8226051439c873f005a009405480b908e634fc6a5965f05ea14d402980f51abe1db41c08d5d245622243e881db10f2182425384772b5e1adca5385ba828b040c054819d0206))) (q (ReplayFast.packedGroup 6 0x6c0e2922f0212020c01d401b8036575c019802e8077043c90f95f4805f537c8b2401b800e4c4c030808d0f4e503401d8083005e006c995810f24c61cec16e81d7004a0c5201dc4af0b7e0d2a017d40d26d6170c024401b824e4c4c8b2800700c202343d487ef0202001c14882b1055a48bc3b781710b42167c999841525e9001e00b801b0076001c017819a807b005c06a4007a8fa001a01dc01703e600be01781a1002e022a017c01b00ca001a00ec0df2029005e00b801b003a005c996801700360344069815f081a00ba00ec4130331005e00e8047002e106c00e9335082e4bdc069803a803b034c026801d002e105c057841b0122034408f803f01ae019c0209303216a00f421f809b00d201141a9404d81a20132024c0492a19013600e8001002e105c20d80d3009a4cd497b90ed007742ac01d809b007a164c950834d10961ed44dc9338809b01ac01f8041260642d401e843f01360c7c0348353021a01162b5809c808316d4411883700d100fe87990df20da06b4871401d802e104420b841b26264a54976931d035a034c8514017800e007402d8041007e0ad41da801700990076003805b007e0ed402082b5009a011400e90a2802f001c1da8071210a005a01fc041000e016c01f815501f900fe003805b00e200fc029815b00aa4f8a029c00700b6010402980d1005a4bb494790e300ce01742428867281a017c03784ad09860f7c2df930880bf06a400b405d8cda19e40ff930680a7001c020805b08664f8c00b802d000e016c21993e325da138425691e924464a3c038908527ca497c0dc8093058251ea020c04102aa4bda020c00700b6014c06990ab076a1114020405b805a061a029d3132542001c03882b9266a47a491785a125aa42149f2804524d642ac0dc820913de011e06890ec803b028c1da81990836001c00b82b523d24f9494a9261245a06e4068801c806b043c00685a520ba4c640309347006a015c023404b801a043c02b801b03ba239c3dd8a18806b4aa482e80350035012608a834a808f031c08d403b888a4ce2017d2ff268a4aa40d690b0802f4b2c15a92c6800f005c068801701a6005c0038075003600fc004808900b61a3c00b800700ea006c01680a1007655fc96f802f008e4b5201dc007003600b4050802f0076488c1cc92408077001c00d802d014200bc01d92d525be011e18292c6807700bc00d8017000e01d402394f1281e026401680a1007e00240448081244e016c053802500e621440418001062e0c5414882c100760eac21c838929a210bc3d18255008607b446b80770d4e11ec214883702160dcc094965d0162079441d883f0eaa14fc3ce882d11aa1cc434c876f0f261faa01dce6507ae0aac01d8afb15f20db451f4047800e006c016803f002e01d400480890102489c023804905fa03fc218808e8093005c0038075001200fc00d808900b607541558253005a02840538025005e000412b8459044601dc23d838f27522de2023c017007e001c03a800900360224039805b29a20094017805c800f001c040401da5da4c4c94a90e7029a428a003c02f002e0004024804d25da034c06880252146439c9658063013600f494a801b005a078406c801d0522011c8ac8007245a169c0e8861524c216bc11880e0800f026c01e81530412001c3f281728093006c016802f002e012406980d1004a012c22c804100be07640e880c100a642ac97b8133245d017e00d802d0d1e171402f85a703be185202fc04108b2088c02990ed24d648bc9508a1525ed014e15a80532445012e00b80d1005e006c024802d07ba07fc978402f80f6005e00d803f005e176c04580170096414c71d83052082017c04481bb285e035202fce3b0bb601b4045404b805a176c01f8319055e4bdc7d1805f009501b6016803f00bf068c2704017805e176c045801b000215bc00b8319055e4bdca1481f0802f176c04585d30bae173c8299065203641a418286752082017c83385910e4e005c00a93ab0385017e2b7857b005a58a40c686d0805f0004017905320c2017c2e480850171017e00d805f005e418404a9053003603148248e3b007e041c00d802f20c200b4347806c818b0f5405cd3e7080101562d28054812b00bc8308191001d02162e585c90b8e005480d904901720b1c2578092805f006c0179335010a52bc53b4085803600b40f980a11f460212017c01b005e06840f9802d01420c347b88085807e0224161868e80ab00b409e80dd03fe0254174402f861a0314017804b8f1e07c2017c01b005a13847e2808b007e068a000d1cd005e00048e080e923a900be0178001238201548ec82af0592400c8e1804b23a90156017800100aa4702017c0012382033401785a5010a470c16691d52836400a042c0cd1da63b540fd91d4805f03340428433000247047698ed523b20abc164900323864754a488851005e016c8ef91e1036e47742c887270b7219d40bc40cd8002470407480ec80d3019c199400180020ed4007400180d246ac000801b01a641f40668413035a4762066c06900020662034c0012356400c01b830d076a03ec39092d9243e464448385a1038a41f406790bf0452117a02ac001015a027c9f185a500aa031a000c00100d2400c157830d23b24f9c8e040698002033403a804b2382046407789b72356464403480d320f9) (q (ReplayFast.packedGroup 6 0x1bb46f18bdb01465adc65e80eb159e5ccc00189bd03020f943ae8364800b00047188025000a004c0058005000238c4006802507025cbc69f8015019206ac5d694b70f9a194c0594015804a002cb97800512a9002e002800700024ff4718800d004a35145118d6f1ab614a41c08113308219bc05d947319261f6c3f081ab06ce1f3c9b288fb01924e5491593711cd648fc61685970d2a04fa002c00700024ff47188025000a00446b74005804a000400380af02b2032471895c100223552000c015001a0094003800508f6002c6b58001176222aca5b80c90f9a196c9df9361023a30ac4938d58800300540128005001635ac00081ab1675002e006800508f614a40568015004a0e0400881db1ab25de4b9796d530821f6c6b38ce304861f3c05482ff296e032455a8bb0800b0054002801700030094005965f0001005e00a8025015a001405480c9005a005c1af800d004a03d4813888d0f9a35240b1827b1a7d005e0068025003a3552002c015001a009400d80050356032447e80171aaa0f1422e4017801a005401280050356032447e801b2b72005c6a58c2508ba1be44934017800e02bc1f08017006900160028019003600540068025019223f424e800d004a1172002c015001a009400280c9157e23f400ec3c51a79001600d8015001a0094002801d1cae5cbc66f8d3f175a18c40c994b7184e1f343e9838926c24d74402980d0ea207b40d2827f04d22c8200ec015004a004e6af82a51aa90016006802500222edc26987d310c6352400383e1015e02b400680250a5218c40c980ab1862032c09b846d000a109c226801280230044003401b802a003401280071a8a006c5d993bb03261f346169361277e021c6b7864d0169006e0068025002a06ac40b80c8802b007c003801b015e00541b98351001a009400e8753123a29744f485d9147e0e4c41d883d2e66055c4858ca700722b3c0c189fb1b590076003801b015e008407c8373001a28fc6d58373147e006c010801f002a27f4464885b0146001c05780f9001a00945ec8cbb2b725da40bb822318b205d40c188a904ca007418a88208043006c00a8373147e008401180288043006c1b98a3f000e02bc00a8021027600346d6402183560dcc51f802b13fa2f6a00fc01b002a0dcc0a4800b004e09b4010801f005e00a4015885b19b100be00a801b0292002c013826d0042007c00380af06e6003452e89e9017e32c2013c01b0016001c057801506e600340f3802713d202fc6d640278036002c0a48015004e00a600380af001a02fc6e3402786e6079c0058149004700ac6f14021801a00845b5802b168500861b9800d147e27a459c401b804200541b983512cca28fc00d81ab004e00ac0114027801a368a011c9fd17c9008600a80190037003c1b98351001a599451f89e91b450066003807f01f1005600a8025282220ec9b097a50032006c6f8965f0051006e1b98025001602c200cc00d06e611ec42d824308065c3ca5b9411107a2f5c0d5802500322b3c5624019802a00341b9847b10b6090c201970f296e504441d93612f4a2f5c43980a30dda03ac11181832ed205dc1a88019219a006c01280b1003b001c05780c305060d9c0128715071627744a2968703ee133c50688c28033001c04b88b505fa03545ef80bd015e25f406d4015800e006c0578373027500060908059000100461c0814a801f0dcc47f899a801b001c07680af004206340088023001a373c00e85d8801b001c076800f005a02bc010818d00220064bd2800d071a008c00380ed002a00840c68bd904f22d32011c2ef002100661a88025039a409c3e687d726c223bcbd28def1ed237b2008c0ed000e00840c680af005a003c01280c906be0fdc0768007002203b40038021031a02bc016800f219611640518018803f0c2c072401d907a05046e7401b804a0bbc0e64019804a010c06483f30c6e0fe2007c00f0d26001c205801e8023105403b400d8a7a044c1db400986e659944e240038006005c82940038022000c04193130036043c006815d0b4a007416091c502460b7c45986ef018e027c02595d700320024931401d8106006c00191c5000e0484a3d80e31431006e00d801100060074989400980c20024003401d800e105405780610106000497b93e5024200dc9358a530582002200dc007015e0044001931300c2020c052800125424cd4090801b03960b0416d90ab24d600c4004401b800e009c05780510b5a008a008c00301064c4c00d80a5001a000400380af0dde0484a0282c1003a01840038f4122764af4019808d0f521e9c9d9936b2962494c03e8973245e00442d080f7069d00760418a1300fa3d044b9817e8037000c041801b142646bc7a0927902fe072c02b8975259d006e001801b004a001c00e92cd082a0eccbf880b68037001c01792cd082a006c967402f804a001c01792cd082a0eca00ec01d000d00be00381c9003b02bc966401b800e020c989866d0eae48bc47381612d79000e00192d4802300dc93c8083000e48bc0bf81510b425282001c0032541002691894b08007020c00d81b7038a48bc001802f005a007400880570942013c00480a5004a0c5418b82a714a6091cc08401d805e00b400d81c5245e06fc0e581b70212049c012831529be020c449801d22ba25cca1690c100f200f416b8908805f) (ReplayFast.packedGroup 2 0x141b9800700024ff47188351000628fcb328de100223732001c00506a20dcc0068007147e599400181ab02ca00249d48da280070014a08800306e628fc1a880011c6220f42c380390022003a001c005001a504441e93650f9e0d44b328373147e001c00093fd1c6200946e88dad015e05649d488c910b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37196 : (runProg 6 (evenMask 217) (s37196,get4 s37196 0) p37196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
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
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h80 h88 h103 h104 h106 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,(R Z6772 u44 44),(R u1 Z3 1)⟩,⟨Z1095,Z4510,(R Z7508 u88 88),Z1095⟩,⟨Z1837,(R Z5514 u106 106),Z1837,Z1837⟩,⟨Z2668,Z5867,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z130 65),Z3719,(R Z6947 u88 88),(R u65 Z130 65)⟩,⟨Z1278,(R Z4654 u106 106),(R (R Z7641 u28 28) u88 88),Z1278⟩,⟨(R (R Z2052 u8 8) u39 39),Z5593,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2859,(R Z6150 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3934,(R Z7180 u104 104),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1444,Z5336,(R Z7754 u118 118),Z1444⟩,⟨(R u109 Z2317 109),Z5678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3031,(R Z6418 u104 104),Z3031,Z3031⟩⟩,⟨⟨Z926,Z4378,Z7310,Z926⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5431,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2515 113),(R Z5768 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3259 u128 128),(R Z6584 u118 118),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R Z6820 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1143 u88 88) u118 118),Z4538,Z7529,(R (R Z1143 u88 88) u118 118)⟩,⟨(R Z1867 u104 104),Z5532,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2720 113),Z5996,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z244,Z3765,Z7003,Z244⟩,⟨Z1335,Z4676,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z1335⟩,⟨(R Z2157 u44 44),Z5614,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2934 113),(R Z6206 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4290,(R Z7219 u104 104),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),Z5367,(R (R Z7796 u64 64) u128 128),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z5701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3050,(R Z6460 u88 88),Z3050,Z3050⟩⟩,⟨⟨Z960,Z4408,(R (R Z7332 u28 28) u88 88),Z960⟩,⟨(R (R Z1654 u88 88) u128 128),Z5451,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2532 49),Z5788,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,(R Z6624 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z6847 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1171,Z4565,(R (R Z7556 u64 64) u128 128),Z1171⟩,⟨Z1940,Z5550,Z1940,Z1940⟩,⟨Z2794,Z6034,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z317 15),Z3821,Z7082,(R u15 Z317 15)⟩,⟨Z1360,Z4700,(R Z7691 u28 28),Z1360⟩,⟨Z2224,Z5639,Z2224,Z2224⟩,⟨Z2970,Z6260,Z2970,Z2970⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4322,(R (R Z7243 u28 28) u118 118),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1495 93),Z5387,(R (R Z7818 u44 44) u118 118),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),Z5720,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3093,(R (R Z6502 u28 28) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z996,Z4436,(R (R Z7361 u64 64) u128 128),Z996⟩,⟨Z1734,Z5469,Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z5812,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3432,Z6664,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3660,(R (R Z6873 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1206,Z4600,(R (R Z7604 u64 64) u128 128),Z1206⟩,⟨(R u103 Z2015 103),Z5574,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),Z6078,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R Z7129 u104 104),(R u65 Z434 65)⟩,⟨Z1400,Z4731,(R (R Z7723 u28 28) u118 118),Z1400⟩,⟨(R (R Z2292 u76 76) u106 106),Z5658,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3003,Z6364,Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4352,(R Z7269 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5412,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z5743,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3158,Z6546,Z3158,Z3158⟩⟩,⟨⟨Z1035,Z4470,(R (R Z7397 u64 64) u128 128),Z1035⟩,⟨(R u103 Z1796 103),Z5496,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,(R Z5851 u106 106),Z2647,Z2647⟩,⟨Z3465,(R (R Z6712 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R Z6799 u44 44),(R u1 Z8 1)⟩,⟨Z1107,Z4515,(R Z7513 u28 28),Z1107⟩,⟨Z1846,Z5519,Z1846,Z1846⟩,⟨Z2672,Z5954,Z2672,Z2672⟩⟩,⟨⟨(R u12 Z156 12),Z3737,(R Z6952 u44 44),(R u12 Z156 12)⟩,⟨(R u93 Z1292 93),(R Z4660 u106 106),(R (R Z7645 u44 44) u88 88),(R u93 Z1292 93)⟩,⟨(R Z2056 u8 8),Z5598,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R (R Z2887 u104 104) u118 118) u128 128),(R (R Z6168 u64 64) u128 128),(R (R (R Z2887 u104 104) u118 118) u128 128),(R (R (R Z2887 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z512,Z4258,Z7202,Z512⟩,⟨Z1452,Z5349,(R (R Z7768 u64 64) u128 128),Z1452⟩,⟨(R u109 Z2321 109),(R Z5689 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,(R Z6430 u118 118),Z3035,Z3035⟩⟩,⟨⟨Z932,Z4383,(R Z7315 u118 118),Z932⟩,⟨(R u93 Z1590 93),(R Z5436 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),(R Z5772 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R (R Z6598 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R Z6826 u88 88),(R u65 Z31 65)⟩,⟨(R (R Z1147 u88 88) u118 118),Z4546,Z7536,(R (R Z1147 u88 88) u118 118)⟩,⟨(R u45 Z1879 45),Z5537,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,(R Z6004 u44 44),Z2742,Z2742⟩⟩,⟨⟨(R u14 Z265 14),Z3774,(R Z7012 u104 104),(R u14 Z265 14)⟩,⟨Z1345,Z4683,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),Z1345⟩,⟨Z2161,Z5619,Z2161,Z2161⟩,⟨Z2947,(R Z6214 u118 118),Z2947,Z2947⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4296,(R Z7228 u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5371,(R (R Z7800 u44 44) u104 104),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5706,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6470 u88 88),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z979,Z4416,(R Z7341 u88 88),Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5455,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R Z5799 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,(R Z6632 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z6855 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1187,Z4572,(R (R Z7571 u44 44) u88 88),Z1187⟩,⟨Z1946,Z5555,Z1946,Z1946⟩,⟨(R Z2810 u39 39),Z6050,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3829,Z7086,(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1381 u28 28),Z4704,(R (R Z7697 u28 28) u104 104),(R Z1381 u28 28)⟩,⟨Z2236,Z5643,Z2236,Z2236⟩,⟨Z2983,(R Z6268 u44 44),Z2983,Z2983⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4330,(R Z7249 u104 104),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5399 u106 106),(R (R (R Z7831 u44 44) u64 64) u128 128),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z5724,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3100 u128 128),(R (R Z6514 u28 28) u118 118),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1005,(R Z4444 u106 106),(R Z7373 u104 104),Z1005⟩,⟨Z1750,(R Z5474 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2604 113),(R Z5838 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3437,(R Z6674 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R (R Z6883 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1214,Z4609,(R Z7608 u104 104),Z1214⟩,⟨(R u103 Z2022 103),Z5578,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2833 103),Z6088,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z455,Z3876,(R (R Z7147 u104 104) u118 118),Z455⟩,⟨Z1404,Z5317,(R Z7736 u118 118),Z1404⟩,⟨(R u45 Z2298 45),Z5663,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3008,(R Z6382 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z896,Z4357,(R (R Z7273 u44 44) u118 118),Z896⟩,⟨(R u93 Z1533 93),Z5416,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),Z5748,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3183,Z6554,Z3183,Z3183⟩⟩,⟨⟨(R Z1040 u88 88),Z4478,Z7492,(R Z1040 u88 88)⟩,⟨(R u103 Z1809 103),Z5500,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2651,Z5855,Z2651,Z2651⟩,⟨Z3491,Z6748,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z6807 u28 28),(R u65 Z19 65)⟩,⟨Z1116,(R Z4526 u106 106),(R Z7519 u28 28),Z1116⟩,⟨Z1853,Z5523,Z1853,Z1853⟩,⟨Z2676,Z5976,Z2676,Z2676⟩⟩,⟨⟨(R u72 Z174 72),Z3756,(R (R Z6971 u28 28) u88 88),(R u72 Z174 72)⟩,⟨Z1307,(R Z4666 u106 106),(R (R Z7652 u88 88) u104 104),Z1307⟩,⟨(R u45 Z2096 45),Z5604,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6184,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4270,Z7206,(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1462 u76 76),(R Z5356 u106 106),(R Z7773 u104 104),(R Z1462 u76 76)⟩,⟨(R u109 Z2325 109),Z5693,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6438,Z3042,Z3042⟩⟩,⟨⟨Z941,Z4388,(R (R Z7319 u64 64) u128 128),Z941⟩,⟨(R (R Z1627 u16 16) u28 28),Z5441,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2524 49),Z5779,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R Z6604 u44 44) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R (R Z6832 u28 28) u44 44),(R u1 Z36 1)⟩,⟨Z1154,Z4551,(R Z7546 u44 44),Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5541,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,(R Z6012 u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z277 72),Z3799,(R (R (R Z7021 u44 44) u64 64) u128 128),(R u72 Z277 72)⟩,⟨Z1349,Z4690,(R (R (R Z7677 u64 64) u88 88) u128 128),Z1349⟩,⟨(R Z2211 u44 44),Z5624,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2957,Z6228,Z2957,Z2957⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4310,(R Z7234 u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1487 93),Z5378,(R Z7804 u104 104),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),Z5711,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6480 u88 88),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z985,Z4422,(R (R Z7346 u28 28) u44 44),Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5460,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z5804,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3372,(R Z6640 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z6860 u104 104),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),Z4584,(R Z7578 u28 28),(R Z1196 u88 88)⟩,⟨Z1957,(R Z5566 u106 106),Z1957,Z1957⟩,⟨Z2818,(R Z6058 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3854,Z7091,(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1385 u28 28),Z4708,(R (R (R Z7707 u28 28) u104 104) u118 118),(R Z1385 u28 28)⟩,⟨Z2240,Z5647,Z2240,Z2240⟩,⟨(R Z2993 u106 106),Z6288,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z830,Z4335,Z7254,Z830⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5403,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5735 u106 106),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3105,(R Z6528 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z1018,Z4450,(R Z7379 u44 44),Z1018⟩,⟨(R Z1762 u106 106),Z5480,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),(R Z5842 u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R (R Z6686 u64 64) u118 118) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3703,(R Z6905 u88 88),(R u65 Z116 65)⟩,⟨(R Z1226 u8 8),Z4615,(R (R Z7622 u64 64) u128 128),(R Z1226 u8 8)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5582,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2843,(R Z6124 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3880,(R (R (R Z7157 u44 44) u64 64) u128 128),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1408,Z5324,(R Z7742 u104 104),Z1408⟩,⟨(R u45 Z2304 45),Z5668,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3016,(R Z6402 u88 88),Z3016,Z3016⟩⟩,⟨⟨Z907,Z4364,(R Z7278 u118 118),Z907⟩,⟨(R u29 Z1555 29),Z5421,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z5752,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3209 u118 118),(R (R Z6566 u64 64) u128 128),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u29 Z1057 29),Z4492,Z7498,(R u29 Z1057 29)⟩,⟨Z1821,Z5504,Z1821,Z1821⟩,⟨Z2659,Z5859,Z2659,Z2659⟩,⟨Z3498,Z6754,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,Z6815,(R u65 Z23 65)⟩,⟨Z1120,Z4531,Z7525,Z1120⟩,⟨Z1860,Z5528,Z1860,Z1860⟩,⟨Z2680,(R Z5984 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R Z191 u76 76),Z3761,(R (R Z6987 u28 28) u118 118),(R Z191 u76 76)⟩,⟨(R Z1328 u28 28),(R Z4670 u106 106),(R (R Z7661 u88 88) u104 104),(R Z1328 u28 28)⟩,⟨(R u109 Z2128 109),Z5608,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2908 49),Z6196,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z554,Z4277,(R (R Z7214 u64 64) u128 128),Z554⟩,⟨(R u29 Z1468 29),Z5361,(R (R (R Z7781 u44 44) u64 64) u128 128),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z5697,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3046,(R (R Z6452 u28 28) u88 88),Z3046,Z3046⟩⟩,⟨⟨Z954,Z4402,(R Z7325 u44 44),Z954⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5447 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z5784,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R (R Z6612 u104 104) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R Z6840 u104 104),(R u1 Z40 1)⟩,⟨Z1164,(R Z4561 u106 106),(R Z7550 u44 44),Z1164⟩,⟨Z1931,Z5546,Z1931,Z1931⟩,⟨Z2754,Z6024,Z2754,Z2754⟩⟩,⟨⟨Z292,Z3811,Z7039,Z292⟩,⟨Z1356,Z4695,(R (R (R Z7687 u64 64) u88 88) u128 128),Z1356⟩,⟨Z2217,(R Z5635 u106 106),Z2217,Z2217⟩,⟨Z2962,Z6244,Z2962,Z2962⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4316,(R Z7239 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1491 93),(R Z5383 u106 106),(R (R (R (R Z7811 u64 64) u104 104) u118 118) u128 128),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5715,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3086,(R (R (R Z6492 u64 64) u88 88) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z990,Z4432,(R (R (R Z7352 u28 28) u64 64) u128 128),Z990⟩,⟨Z1725,Z5464,Z1725,Z1725⟩,⟨(R u49 Z2586 49),Z5808,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3384,(R Z6654 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z6865 u44 44),Z88⟩,⟨Z1200,(R Z4594 u106 106),(R (R Z7583 u28 28) u118 118),Z1200⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5570 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2822,Z6068,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z408 1),Z3860,(R Z7099 u104 104),(R u1 Z408 1)⟩,⟨Z1392,Z4720,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z1392⟩,⟨Z2276,Z5652,Z2276,Z2276⟩,⟨(R Z2997 u106 106),(R Z6354 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4346,(R (R Z7264 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),Z5408,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5739,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6538 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1025,Z4462,(R (R Z7387 u64 64) u128 128),Z1025⟩,⟨(R Z1787 u39 39),(R Z5492 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2626,(R Z5846 u106 106),Z2626,Z2626⟩,⟨Z3460,(R (R Z6700 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,Z6918,(R u65 Z126 65)⟩,⟨(R u29 Z1260 29),Z4620,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u29 Z1260 29)⟩,⟨Z2042,Z5586,Z2042,Z2042⟩,⟨Z2850,Z6136,Z2850,Z2850⟩⟩,⟨⟨(R u14 Z476 14),Z3884,Z7174,(R u14 Z476 14)⟩,⟨Z1412,Z5329,(R Z7748 u44 44),Z1412⟩,⟨(R u109 Z2313 109),Z5674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3026,(R Z6408 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z922,Z4370,(R (R Z7291 u64 64) u128 128),Z922⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5427,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2511 113),Z5757,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R Z6572 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4496,(R Z7502 u88 88),(R u93 Z1077 93)⟩,⟨Z1828,Z5509,Z1828,Z1828⟩,⟨Z2663,Z5863,Z2663,Z2663⟩,⟨Z3506,Z6758,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R (R Z6778 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z1096,Z4512,(R Z7509 u88 88),Z1096⟩,⟨(R Z1840 u44 44),Z5515,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2669,Z5868,Z2669,Z2669⟩⟩,⟨⟨Z141,Z3724,(R Z6948 u28 28),Z141⟩,⟨(R u93 Z1281 93),(R Z4655 u106 106),(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u93 Z1281 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5595,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2861 u64 64),(R Z6152 u118 118),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3963,(R Z7181 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨Z1446,Z5338,(R (R Z7758 u64 64) u128 128),Z1446⟩,⟨(R u109 Z2318 109),Z5679,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3032,(R Z6420 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z927,Z4380,Z7311,Z927⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z5769 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),Z6588,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R (R Z6821 u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z1144 u88 88) u118 118),Z4541,(R (R Z7530 u64 64) u128 128),(R (R Z1144 u88 88) u118 118)⟩,⟨(R Z1869 u104 104),Z5533,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2731 u118 118),(R Z5998 u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z247,Z3767,(R (R Z7008 u64 64) u128 128),Z247⟩,⟨Z1337,Z4678,(R (R Z7667 u44 44) u88 88),Z1337⟩,⟨(R Z2158 u44 44),Z5615,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2939 113),(R Z6207 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4293,Z7221,(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),Z5368,(R (R Z7797 u44 44) u104 104),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z5702,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,(R (R Z6462 u88 88) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z962,Z4410,(R (R Z7336 u44 44) u88 88),Z962⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨(R u113 Z2550 113),(R Z5796 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R Z6848 u104 104),(R u1 Z45 1)⟩,⟨Z1172,Z4566,(R (R (R Z7560 u64 64) u118 118) u128 128),Z1172⟩,⟨Z1941,(R Z5552 u106 106),Z1941,Z1941⟩,⟨Z2796,Z6035,Z2796,Z2796⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3823,(R Z7083 u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1375,Z4701,(R (R Z7692 u28 28) u118 118),Z1375⟩,⟨Z2225,Z5640,Z2225,Z2225⟩,⟨Z2973,(R Z6262 u104 104),Z2973,Z2973⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4326,(R Z7245 u28 28),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1496 93),Z5388,(R Z7819 u44 44),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5721,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3094,(R (R Z6504 u28 28) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z999,(R Z4441 u106 106),(R (R Z7369 u64 64) u128 128),Z999⟩,⟨Z1735,Z5470,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z5813,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3433,Z6668,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R (R (R Z6877 u64 64) u118 118) u128 128),(R u1 Z99 1)⟩,⟨Z1208,Z4602,(R (R Z7605 u44 44) u104 104),Z1208⟩,⟨(R u103 Z2016 103),Z5575,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2830 103),Z6080,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R (R Z7136 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1401,Z4732,(R (R (R (R Z7726 u28 28) u64 64) u118 118) u128 128),Z1401⟩,⟨(R Z2293 u76 76),Z5659,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3004,Z6366,Z3004,Z3004⟩⟩,⟨⟨Z883,Z4354,(R Z7270 u104 104),Z883⟩,⟨(R u93 Z1528 93),Z5413,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z5744,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3180 u64 64),Z6548,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z1036 u88 88),Z4474,(R Z7489 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1797 103),Z5497,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2648,(R Z5852 u106 106),Z2648,Z2648⟩,⟨Z3467,(R Z6719 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,Z6803,(R u1 Z11 1)⟩,⟨Z1108,Z4516,(R (R Z7515 u28 28) u44 44),Z1108⟩,⟨Z1847,Z5520,Z1847,Z1847⟩,⟨Z2673,Z5956,Z2673,Z2673⟩⟩,⟨⟨(R u12 Z161 12),Z3738,Z6953,(R u12 Z161 12)⟩,⟨(R u93 Z1293 93),(R Z4662 u106 106),(R Z7646 u88 88),(R u93 Z1293 93)⟩,⟨Z2083,(R Z5601 u106 106),Z2083,Z2083⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),Z6171,(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4260,(R Z7203 u88 88),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1454,Z5350,(R (R Z7769 u44 44) u104 104),Z1454⟩,⟨(R u109 Z2322 109),(R Z5690 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,(R Z6432 u118 118),Z3037,Z3037⟩⟩,⟨⟨Z933,Z4384,Z7316,Z933⟩,⟨(R u93 Z1592 93),Z5437,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z5773 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R (R Z6599 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R (R Z6828 u64 64) u88 88) u128 128),(R u65 Z32 65)⟩,⟨Z1148,Z4547,Z7537,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5538,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2743,Z6006,Z2743,Z2743⟩⟩,⟨⟨(R u14 Z267 14),Z3793,(R (R (R Z7015 u64 64) u104 104) u128 128),(R u14 Z267 14)⟩,⟨Z1346,Z4684,(R (R Z7673 u88 88) u118 118),Z1346⟩,⟨(R Z2162 u44 44),Z5620,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2949,Z6218,Z2949,Z2949⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4298,(R (R Z7230 u88 88) u104 104),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z5373,(R (R Z7801 u44 44) u104 104),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5707,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6472 u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z980,Z4417,(R (R (R Z7342 u64 64) u88 88) u128 128),Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),(R Z5800 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3353,(R (R Z6634 u44 44) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R (R Z6856 u44 44) u104 104),(R u65 Z65 65)⟩,⟨Z1192,Z4576,(R Z7572 u88 88),Z1192⟩,⟨Z1947,Z5556,Z1947,Z1947⟩,⟨Z2815,Z6052,Z2815,Z2815⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3830,(R Z7088 u44 44),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1382 u28 28),Z4705,(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z1382 u28 28)⟩,⟨Z2237,Z5644,Z2237,Z2237⟩,⟨Z2985,(R Z6274 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4331,(R Z7250 u44 44),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1500,(R Z5400 u106 106),(R (R (R Z7832 u44 44) u64 64) u128 128),Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5732 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3101 u128 128),(R (R Z6516 u28 28) u118 118),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1008,Z4446,(R Z7374 u104 104),Z1008⟩,⟨(R Z1759 u106 106),Z5476,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2605 113),(R Z5839 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3439,(R Z6676 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,Z6887,(R u1 Z103 1)⟩,⟨Z1216,Z4610,(R (R (R Z7611 u64 64) u104 104) u128 128),Z1216⟩,⟨(R (R u103 Z2024 103) u104 104),Z5579,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2835,Z6090,Z2835,Z2835⟩⟩,⟨⟨Z459,Z3877,(R Z7148 u104 104),Z459⟩,⟨Z1405,Z5318,Z7738,Z1405⟩,⟨(R u45 Z2299 45),(R Z5665 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3009,Z6386,Z3009,Z3009⟩⟩,⟨⟨Z900,Z4358,(R Z7275 u44 44),Z900⟩,⟨(R u93 Z1535 93),Z5417,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2498 49),Z5749,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R (R Z3205 u118 118) u128 128),Z6556,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4486 u106 106),(R Z7494 u44 44),(R Z1041 u88 88)⟩,⟨Z1815,Z5501,Z1815,Z1815⟩,⟨Z2652,Z5856,Z2652,Z2652⟩,⟨Z3493,Z6751,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,Z6808,(R u65 Z20 65)⟩,⟨Z1117,(R Z4527 u106 106),(R (R (R Z7521 u28 28) u64 64) u128 128),Z1117⟩,⟨Z1854,(R Z5525 u106 106),Z1854,Z1854⟩,⟨Z2677,Z5978,Z2677,Z2677⟩⟩,⟨⟨(R u72 Z179 72),Z3758,(R (R Z6974 u88 88) u104 104),(R u72 Z179 72)⟩,⟨Z1316,(R Z4667 u106 106),(R Z7654 u88 88),Z1316⟩,⟨Z2107,Z5605,Z2107,Z2107⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128),(R Z6190 u28 28),(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4271,(R Z7208 u44 44),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1463 u76 76),Z5357,(R (R (R Z7775 u64 64) u104 104) u128 128),(R Z1463 u76 76)⟩,⟨(R u109 Z2326 109),Z5694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6440,Z3043,Z3043⟩⟩,⟨⟨Z942,(R Z4394 u106 106),(R Z7320 u88 88),Z942⟩,⟨(R (R Z1628 u28 28) u64 64),Z5442,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z5780,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R Z6606 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R Z6833 u28 28),(R u1 Z37 1)⟩,⟨Z1155,Z4552,(R (R Z7547 u44 44) u118 118),Z1155⟩,⟨Z1924,Z5542,Z1924,Z1924⟩,⟨Z2751,Z6014,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z285 72),Z3800,(R Z7022 u118 118),(R u72 Z285 72)⟩,⟨Z1353,Z4691,(R (R Z7678 u88 88) u118 118),Z1353⟩,⟨(R Z2212 u44 44),(R Z5632 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2958,(R (R Z6230 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4312,(R Z7235 u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1488 93),Z5379,(R Z7805 u104 104),(R u93 Z1488 93)⟩,⟨Z2382,Z5712,Z2382,Z2382⟩,⟨Z3080,(R Z6484 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z986,Z4426,(R (R Z7348 u28 28) u118 118),Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5461,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),Z5805,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3373,(R Z6644 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R (R (R Z6862 u64 64) u104 104) u128 128),(R u65 Z69 65)⟩,⟨(R Z1197 u88 88),Z4586,(R (R Z7580 u28 28) u104 104),(R Z1197 u88 88)⟩,⟨Z1968,(R Z5567 u106 106),Z1968,Z1968⟩,⟨(R u103 Z2819 103),Z6062,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3855,Z7092,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1388,Z4712,(R (R Z7708 u28 28) u104 104),Z1388⟩,⟨Z2241,Z5648,Z2241,Z2241⟩,⟨Z2994,(R (R Z6290 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4336,(R (R Z7256 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),Z5404,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5736 u106 106),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1019,Z4451,(R Z7381 u44 44),Z1019⟩,⟨(R Z1763 u106 106),(R Z5488 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2615 113),(R Z5843 u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R (R (R Z6688 u64 64) u118 118) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3706,(R Z6906 u28 28),(R u65 Z117 65)⟩,⟨(R Z1227 u8 8),Z4616,(R (R (R Z7626 u64 64) u118 118) u128 128),(R Z1227 u8 8)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5583,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2844,(R Z6128 u28 28),Z2844,Z2844⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3881,(R (R Z7162 u64 64) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1409,Z5325,(R (R Z7743 u104 104) u118 118),Z1409⟩,⟨(R u45 Z2306 45),Z5670,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3017,(R Z6403 u88 88),Z3017,Z3017⟩⟩,⟨⟨Z908,Z4366,Z7280,Z908⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5422,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2508 113),(R Z5754 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R (R Z6567 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z1065,Z4493,Z7499,Z1065⟩,⟨Z1822,Z5505,Z1822,Z1822⟩,⟨Z2660,Z5860,Z2660,Z2660⟩,⟨Z3500,Z6755,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R (R Z6817 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1121,Z4534,(R Z7526 u118 118),Z1121⟩,⟨Z1864,Z5529,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R Z5988 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R (R (R Z6991 u28 28) u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1329 u28 28),(R Z4671 u106 106),(R (R (R Z7662 u88 88) u104 104) u118 118),(R Z1329 u28 28)⟩,⟨(R Z2133 u106 106),(R Z5610 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z6198,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,Z4278,(R Z7215 u88 88),Z558⟩,⟨(R u29 Z1469 29),Z5362,(R Z7782 u118 118),(R u29 Z1469 29)⟩,⟨(R u45 Z2331 45),Z5698,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3047,(R Z6454 u88 88),Z3047,Z3047⟩⟩,⟨⟨Z955,Z4403,(R Z7327 u118 118),Z955⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5448,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),Z5785,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,(R Z6614 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z6841 u44 44),(R u1 Z41 1)⟩,⟨Z1167,(R Z4562 u106 106),(R (R (R Z7551 u44 44) u64 64) u128 128),Z1167⟩,⟨Z1934,Z5547,Z1934,Z1934⟩,⟨Z2757,(R (R Z6026 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z298 u78 78),Z3813,(R Z7042 u28 28),(R Z298 u78 78)⟩,⟨Z1357,Z4696,(R Z7688 u28 28),Z1357⟩,⟨Z2219,(R Z5636 u106 106),Z2219,Z2219⟩,⟨Z2964,(R Z6246 u88 88),Z2964,Z2964⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4317,(R (R Z7240 u28 28) u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),Z5384,(R (R (R Z7814 u64 64) u104 104) u128 128),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5716,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3087,(R Z6494 u28 28),Z3087,Z3087⟩⟩,⟨⟨Z992,Z4433,(R Z7354 u104 104),Z992⟩,⟨Z1729,(R Z5466 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2587 49),Z5809,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3385,(R Z6656 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R Z6866 u44 44),(R u1 Z89 1)⟩,⟨Z1202,(R Z4595 u106 106),(R (R (R Z7587 u28 28) u64 64) u128 128),Z1202⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5571 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u103 Z2823 103),(R Z6070 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R (R Z7106 u64 64) u128 128),(R u1 Z415 1)⟩,⟨Z1394,Z4722,(R (R Z7718 u28 28) u118 118),Z1394⟩,⟨Z2285,Z5653,Z2285,Z2285⟩,⟨(R Z2998 u106 106),(R Z6358 u28 28),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4349,(R (R Z7265 u44 44) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5409,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u80 Z2468 80),Z5740,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6540 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1029,Z4463,(R (R (R Z7391 u64 64) u118 118) u128 128),Z1029⟩,⟨(R Z1788 u39 39),(R Z5493 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2628,(R Z5847 u106 106),Z2628,Z2628⟩,⟨Z3462,(R (R Z6706 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R Z6921 u28 28),(R u65 Z127 65)⟩,⟨(R u29 Z1261 29),(R Z4650 u106 106),(R (R (R Z7636 u28 28) u44 44) u88 88),(R u29 Z1261 29)⟩,⟨Z2044,Z5587,Z2044,Z2044⟩,⟨Z2852,(R Z6140 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u14 Z478 14),Z3885,Z7175,(R u14 Z478 14)⟩,⟨Z1440,(R Z5333 u106 106),(R (R Z7749 u44 44) u118 118),Z1440⟩,⟨(R u109 Z2314 109),Z5675,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3028,Z6410,Z3028,Z3028⟩⟩,⟨⟨Z923,Z4373,Z7307,Z923⟩,⟨(R u29 Z1566 29),Z5428,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z5758,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,Z6578,Z3237,Z3237⟩⟩,⟨⟨(R u93 Z1082 93),Z4502,(R Z7503 u88 88),(R u93 Z1082 93)⟩,⟨Z1830,Z5510,Z1830,Z1830⟩,⟨Z2665,Z5864,Z2665,Z2665⟩,⟨Z3508,(R (R Z6763 u64 64) u128 128),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R Z6794 u88 88),(R u1 Z6 1)⟩,⟨Z1105,Z4513,(R (R (R Z7511 u64 64) u88 88) u128 128),Z1105⟩,⟨(R Z1842 u44 44),Z5516,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2670,Z5870,Z2670,Z2670⟩⟩,⟨⟨(R u12 Z149 12),Z3733,Z6949,(R u12 Z149 12)⟩,⟨(R u93 Z1286 93),(R Z4656 u106 106),(R Z7643 u88 88),(R u93 Z1286 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5596,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2862 u64 64),Z6156,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4254,Z7182,(R (R Z510 u78 78) u106 106)⟩,⟨Z1448,(R Z5345 u106 106),(R (R (R Z7762 u64 64) u118 118) u128 128),Z1448⟩,⟨(R u109 Z2319 109),(R Z5687 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3033,(R Z6424 u44 44),Z3033,Z3033⟩⟩,⟨⟨Z930,Z4381,(R Z7313 u44 44),Z930⟩,⟨(R u93 Z1581 93),Z5433,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z5770 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),Z6592,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z6822 u44 44) u88 88),(R u65 Z29 65)⟩,⟨(R (R Z1145 u88 88) u118 118),Z4542,(R Z7532 u44 44),(R (R Z1145 u88 88) u118 118)⟩,⟨(R Z1870 u104 104),(R Z5535 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2736,(R Z6000 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u14 Z256 14),Z3771,(R (R Z7009 u44 44) u104 104),(R u14 Z256 14)⟩,⟨Z1342,Z4680,(R (R (R Z7668 u44 44) u88 88) u118 118),Z1342⟩,⟨(R Z2159 u44 44),Z5616,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2942,(R Z6208 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4294,Z7224,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1476 29),Z5369,(R (R (R Z7798 u44 44) u104 104) u118 118),(R u29 Z1476 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5703,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3052,(R (R Z6464 u88 88) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z967,Z4414,(R Z7337 u88 88),Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5453,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z5797 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3341,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z6849 u44 44),(R u65 Z62 65)⟩,⟨Z1173,Z4568,(R (R Z7567 u28 28) u88 88),Z1173⟩,⟨Z1943,Z5553,Z1943,Z1943⟩,⟨Z2802,Z6038,Z2802,Z2802⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3825,(R Z7084 u28 28),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1376,Z4702,(R Z7695 u28 28),Z1376⟩,⟨Z2230,Z5641,Z2230,Z2230⟩,⟨Z2976,(R Z6266 u44 44),Z2976,Z2976⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4327,(R (R (R Z7247 u28 28) u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1497 93),Z5389,(R (R (R Z7822 u44 44) u64 64) u128 128),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),Z5722,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3098,(R (R Z6508 u28 28) u44 44),Z3098,Z3098⟩⟩,⟨⟨Z1001,(R Z4442 u106 106),(R (R Z7370 u44 44) u104 104),Z1001⟩,⟨Z1736,Z5471,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z5815,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,(R (R Z6670 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R (R Z6880 u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1210,Z4604,(R Z7606 u104 104),Z1210⟩,⟨(R u103 Z2020 103),Z5576,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2831,(R Z6082 u118 118),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z7139,(R u65 Z446 65)⟩,⟨Z1402,Z5313,(R Z7733 u104 104),Z1402⟩,⟨(R (R Z2294 u76 76) u106 106),Z5661,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3005,Z6378,Z3005,Z3005⟩⟩,⟨⟨Z894,Z4355,(R (R (R Z7271 u64 64) u104 104) u128 128),Z894⟩,⟨(R u93 Z1530 93),Z5414,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),Z5745,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3181 u64 64),(R Z6550 u118 118),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1037 u88 88),Z4476,(R Z7490 u28 28),(R Z1037 u88 88)⟩,⟨Z1800,Z5498,Z1800,Z1800⟩,⟨Z2649,Z5853,Z2649,Z2649⟩,⟨Z3488,(R Z6724 u44 44),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3542,(R (R Z6805 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z1111,Z4519,(R Z7516 u28 28),Z1111⟩,⟨Z1848,Z5521,Z1848,Z1848⟩,⟨Z2674,Z5962,Z2674,Z2674⟩⟩,⟨⟨(R Z164 u8 8),Z3739,(R (R Z6958 u64 64) u128 128),(R Z164 u8 8)⟩,⟨(R u93 Z1299 93),(R Z4663 u106 106),(R Z7648 u88 88),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z5602,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u118 118),Z6178,(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u12 Z516 12),Z4262,(R Z7204 u28 28),(R u12 Z516 12)⟩,⟨Z1457,Z5352,(R Z7770 u104 104),Z1457⟩,⟨(R u109 Z2323 109),(R Z5691 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6434,Z3038,Z3038⟩⟩,⟨⟨Z934,Z4386,Z7317,Z934⟩,⟨(R u93 Z1594 93),Z5438,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z5774,Z2522,Z2522⟩,⟨Z3319,(R (R Z6600 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z6829 u28 28),(R u65 Z34 65)⟩,⟨Z1149,Z4548,(R (R Z7538 u64 64) u128 128),Z1149⟩,⟨(R u109 Z1905 109),Z5539,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z6008,Z2748,Z2748⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R Z7016 u44 44),(R Z270 u8 8)⟩,⟨Z1347,Z4686,(R Z7674 u88 88),Z1347⟩,⟨Z2189,Z5621,Z2189,Z2189⟩,⟨Z2950,Z6220,Z2950,Z2950⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4302,(R (R Z7231 u44 44) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1485 93),Z5376,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z5708,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R Z6474 u88 88) u118 118),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z983,Z4418,(R Z7343 u28 28),Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z5801 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,(R (R Z6636 u44 44) u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z6857 u104 104),(R u65 Z66 65)⟩,⟨Z1193,Z4578,(R Z7575 u88 88),Z1193⟩,⟨Z1949,Z5557,Z1949,Z1949⟩,⟨(R u103 Z2816 103),(R Z6054 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u72 Z380 72),Z3843,Z7089,(R u72 Z380 72)⟩,⟨(R Z1383 u28 28),Z4706,(R (R (R Z7705 u28 28) u44 44) u104 104),(R Z1383 u28 28)⟩,⟨Z2238,Z5645,Z2238,Z2238⟩,⟨Z2987,Z6278,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4332,Z7251,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1501 29),(R Z5401 u106 106),(R Z7833 u118 118),(R u29 Z1501 29)⟩,⟨Z2435,(R Z5733 u106 106),Z2435,Z2435⟩,⟨(R Z3103 u128 128),(R Z6520 u28 28),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z1013 u28 28),Z4447,(R (R (R Z7376 u64 64) u104 104) u128 128),(R Z1013 u28 28)⟩,⟨(R Z1760 u106 106),Z5477,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2612 113),(R Z5840 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,(R Z6678 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,(R (R Z6900 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1219,Z4612,(R Z7612 u44 44),Z1219⟩,⟨(R (R u103 Z2025 103) u104 104),Z5580,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2840,(R (R Z6100 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3878,(R (R (R Z7151 u64 64) u104 104) u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1406,Z5322,(R (R Z7740 u64 64) u128 128),Z1406⟩,⟨(R u45 Z2300 45),Z5666,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3011,(R (R Z6398 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨Z904,Z4362,(R Z7276 u44 44),Z904⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z5750,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3206 u118 118) u128 128),Z6560,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z1042,(R Z4487 u106 106),Z7495,Z1042⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨Z2653,Z5857,Z2653,Z2653⟩,⟨Z3495,(R Z6752 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R Z6810 u104 104),(R u65 Z21 65)⟩,⟨Z1118,(R Z4528 u106 106),Z7522,Z1118⟩,⟨Z1858,Z5526,Z1858,Z1858⟩,⟨Z2678,Z5980,Z2678,Z2678⟩⟩,⟨⟨(R u72 Z180 72),Z3759,(R (R Z6975 u44 44) u88 88),(R u72 Z180 72)⟩,⟨Z1317,(R Z4668 u106 106),(R (R (R Z7659 u64 64) u88 88) u128 128),Z1317⟩,⟨(R u109 Z2121 109),Z5606,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z6192 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4274,Z7212,(R u12 Z522 12)⟩,⟨(R Z1464 u76 76),Z5358,(R Z7776 u44 44),(R Z1464 u76 76)⟩,⟨(R u109 Z2328 109),Z5695,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6444,Z3044,Z3044⟩⟩,⟨⟨Z943,(R Z4395 u106 106),(R Z7321 u28 28),Z943⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5443,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2526 49),Z5781,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z6608 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z6834 u28 28) u118 118),(R u1 Z38 1)⟩,⟨Z1158,Z4553,(R Z7548 u44 44),Z1158⟩,⟨Z1925,(R Z5544 u106 106),Z1925,Z1925⟩,⟨Z2752,Z6016,Z2752,Z2752⟩⟩,⟨⟨(R u72 Z286 72),Z3801,(R (R Z7026 u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1354,Z4692,(R (R (R (R Z7681 u64 64) u88 88) u118 118) u128 128),Z1354⟩,⟨(R Z2213 u44 44),(R Z5633 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2959,(R (R Z6232 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4313,(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5380,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z5713,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3081,(R Z6488 u88 88),Z3081,Z3081⟩⟩,⟨⟨Z988,Z4427,(R Z7349 u28 28),Z988⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z5806,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3375,(R (R (R Z6651 u44 44) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R Z6863 u44 44),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),Z4587,(R (R Z7581 u28 28) u44 44),(R Z1198 u88 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5568 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2820,Z6064,Z2820,Z2820⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3858,Z7093,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1390,Z4714,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z1390⟩,⟨Z2273,Z5649,Z2273,Z2273⟩,⟨(R Z2995 u106 106),(R (R Z6292 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4342 u106 106),(R Z7257 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5405,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5737 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6534,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1023,Z4452,(R (R (R Z7382 u44 44) u64 64) u128 128),Z1023⟩,⟨Z1765,(R Z5489 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R Z5844 u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,Z6692,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,Z6907,(R u65 Z118 65)⟩,⟨Z1254,Z4618,(R (R Z7629 u64 64) u128 128),Z1254⟩,⟨(R u103 Z2029 103),Z5584,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,Z6130,Z2846,Z2846⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3882,(R (R (R Z7166 u64 64) u118 118) u128 128),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1410,Z5326,(R Z7745 u104 104),Z1410⟩,⟨(R u45 Z2307 45),Z5671,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3018,(R Z6404 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z920,Z4368,(R (R Z7282 u64 64) u128 128),Z920⟩,⟨(R u29 Z1557 29),(R Z5424 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z5755,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3233 u64 64),(R (R Z6568 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1070 93),Z4494,(R (R Z7500 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1824,Z5507,Z1824,Z1824⟩,⟨Z2661,Z5861,Z2661,Z2661⟩,⟨Z3501,(R Z6756 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R (R Z6818 u28 28) u88 88),(R u65 Z25 65)⟩,⟨Z1127,Z4535,Z7527,Z1127⟩,⟨(R Z1865 u104 104),Z5530,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2705,Z5990,Z2705,Z2705⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R Z6994 u44 44),(R u1 Z200 1)⟩,⟨(R Z1330 u28 28),(R Z4672 u106 106),(R (R Z7663 u88 88) u104 104),(R Z1330 u28 28)⟩,⟨Z2146,Z5612,Z2146,Z2146⟩,⟨(R u113 Z2927 113),Z6200,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4280,(R Z7216 u28 28),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),Z5363,(R (R Z7786 u64 64) u128 128),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z5699,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3048,(R Z6456 u88 88),Z3048,Z3048⟩⟩,⟨⟨Z957,Z4404,Z7330,Z957⟩,⟨(R u80 Z1638 80),Z5449,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),Z5786,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,(R Z6616 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z6843 u118 118),(R u1 Z42 1)⟩,⟨Z1169,(R Z4563 u106 106),Z7553,Z1169⟩,⟨Z1936,Z5548,Z1936,Z1936⟩,⟨Z2787,(R (R Z6028 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z300,Z3816,Z7054,Z300⟩,⟨Z1358,Z4697,(R (R Z7689 u28 28) u104 104),Z1358⟩,⟨Z2220,(R Z5637 u106 106),Z2220,Z2220⟩,⟨Z2965,(R Z6251 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4318,(R (R Z7241 u28 28) u44 44),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),Z5385,(R (R (R Z7816 u64 64) u104 104) u128 128),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5718 u106 106),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3088,(R Z6496 u28 28),Z3088,Z3088⟩⟩,⟨⟨Z993,Z4434,(R Z7355 u44 44),Z993⟩,⟨Z1730,Z5467,Z1730,Z1730⟩,⟨(R u49 Z2588 49),Z5810,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3390,Z6658,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3653,(R (R (R Z6868 u44 44) u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1203,(R Z4596 u106 106),(R Z7589 u104 104),Z1203⟩,⟨(R Z1975 u118 118),Z5572,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u103 Z2827 103),(R Z6074 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z420 1),Z3864,(R (R Z7110 u88 88) u104 104),(R u1 Z420 1)⟩,⟨Z1395,Z4726,(R Z7719 u28 28),Z1395⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5656 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2999,(R Z6360 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4350,(R Z7266 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5410,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2474 80),Z5741,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6542 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1030,Z4466,(R (R Z7394 u64 64) u128 128),Z1030⟩,⟨Z1789,Z5494,Z1789,Z1789⟩,⟨Z2645,(R Z5848 u106 106),Z2645,Z2645⟩,⟨Z3463,(R (R Z6708 u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R (R Z6931 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u29 Z1266 29),(R Z4651 u106 106),(R (R Z7637 u28 28) u88 88),(R u29 Z1266 29)⟩,⟨Z2047,(R Z5591 u106 106),Z2047,Z2047⟩,⟨Z2853,(R Z6144 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3886,(R Z7176 u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨Z1441,Z5334,(R Z7751 u44 44),Z1441⟩,⟨(R u109 Z2315 109),Z5676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3029,Z6412,Z3029,Z3029⟩⟩,⟨⟨Z924,Z4374,(R Z7308 u88 88),Z924⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5429,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2513 113),Z5759,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3255,Z6580,Z3255,Z3255⟩⟩,⟨⟨(R u93 Z1083 93),Z4506,(R (R Z7505 u44 44) u88 88),(R u93 Z1083 93)⟩,⟨Z1831,Z5511,Z1831,Z1831⟩,⟨Z2666,Z5865,Z2666,Z2666⟩,⟨Z3517,(R Z6768 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R Z6795 u28 28),(R u1 Z7 1)⟩,⟨Z1106,Z4514,(R Z7512 u28 28),Z1106⟩,⟨(R Z1843 u44 44),Z5517,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2671,Z5871,Z2671,Z2671⟩⟩,⟨⟨(R u12 Z150 12),Z3735,Z6950,(R u12 Z150 12)⟩,⟨(R u93 Z1287 93),(R Z4659 u106 106),(R (R Z7644 u88 88) u104 104),(R u93 Z1287 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5597,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2865 u64 64),Z6164,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4256,(R (R Z7187 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1450,Z5347,(R (R Z7765 u64 64) u128 128),Z1450⟩,⟨(R u109 Z2320 109),(R Z5688 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,Z6428,Z3034,Z3034⟩⟩,⟨⟨Z931,Z4382,Z7314,Z931⟩,⟨(R u93 Z1583 93),Z5434,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),(R Z5771 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,Z6596,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z6823 u88 88),(R u65 Z30 65)⟩,⟨(R Z1146 u118 118),Z4543,Z7533,(R Z1146 u118 118)⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨Z2737,(R Z6002 u44 44),Z2737,Z2737⟩⟩,⟨⟨(R u14 Z264 14),Z3773,(R (R Z7011 u104 104) u118 118),(R u14 Z264 14)⟩,⟨Z1344,Z4682,(R (R Z7670 u44 44) u88 88),Z1344⟩,⟨(R Z2160 u44 44),(R Z5618 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2946,Z6210,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z567 12),Z4295,(R (R Z7227 u28 28) u88 88),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),Z5370,(R (R Z7799 u44 44) u104 104),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5704,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3054,(R (R Z6468 u44 44) u88 88),Z3054,Z3054⟩⟩,⟨⟨Z968,Z4415,(R (R Z7338 u88 88) u118 118),Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5798 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z6630 u44 44),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z6853,(R u65 Z63 65)⟩,⟨Z1186,Z4569,(R (R Z7570 u88 88) u104 104),Z1186⟩,⟨Z1945,Z5554,Z1945,Z1945⟩,⟨Z2805,Z6046,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z332 72),Z3826,Z7085,(R u72 Z332 72)⟩,⟨Z1380,Z4703,(R (R (R Z7696 u28 28) u64 64) u128 128),Z1380⟩,⟨Z2235,Z5642,Z2235,Z2235⟩,⟨Z2979,(R Z6267 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4328,Z7248,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1498 93),(R Z5398 u106 106),(R (R (R (R Z7826 u44 44) u64 64) u118 118) u128 128),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5723,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3099 u128 128),(R Z6512 u28 28),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1002,(R Z4443 u106 106),(R (R Z7372 u104 104) u118 118),Z1002⟩,⟨Z1737,Z5472,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z5816,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3436,(R (R Z6672 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R (R Z6882 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1212,Z4608,(R (R Z7607 u104 104) u118 118),Z1212⟩,⟨(R u103 Z2021 103),Z5577,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),Z6086,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R (R Z7144 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1403,Z5315,(R Z7734 u44 44),Z1403⟩,⟨(R u45 Z2297 45),Z5662,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3006,Z6380,Z3006,Z3006⟩⟩,⟨⟨Z895,Z4356,(R Z7272 u44 44),Z895⟩,⟨(R u93 Z1531 93),Z5415,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z5747,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3182 u64 64),(R Z6552 u118 118),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1038 u88 88),Z4477,Z7491,(R Z1038 u88 88)⟩,⟨(R u103 Z1808 103),Z5499,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2650,Z5854,Z2650,Z2650⟩,⟨Z3489,(R Z6741 u44 44),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R Z6806 u88 88),(R u1 Z18 1)⟩,⟨Z1114,Z4520,(R (R Z7517 u28 28) u118 118),Z1114⟩,⟨Z1852,Z5522,Z1852,Z1852⟩,⟨Z2675,Z5974,Z2675,Z2675⟩⟩,⟨⟨(R u72 Z173 72),Z3741,(R Z6959 u88 88),(R u72 Z173 72)⟩,⟨Z1304,(R Z4664 u106 106),(R (R (R Z7651 u64 64) u88 88) u128 128),Z1304⟩,⟨(R u45 Z2095 45),Z5603,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128),Z6182,(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128),(R (R (R (R Z2890 u88 88) u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4266,Z7205,(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1460 u76 76),Z5354,(R (R Z7771 u104 104) u118 118),(R Z1460 u76 76)⟩,⟨(R u109 Z2324 109),(R Z5692 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z6436,Z3041,Z3041⟩⟩,⟨⟨Z936,Z4387,Z7318,Z936⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z5775,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3320,(R (R Z6602 u44 44) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z6831 u28 28) u104 104),Z35⟩,⟨Z1151,Z4550,(R (R (R Z7545 u64 64) u104 104) u128 128),Z1151⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5540,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2749,(R Z6010 u118 118),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z276 72),Z3795,(R (R Z7017 u44 44) u118 118),(R u72 Z276 72)⟩,⟨Z1348,Z4687,(R Z7675 u88 88),Z1348⟩,⟨Z2209,Z5623,Z2209,Z2209⟩,⟨Z2953,Z6226,Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4306,(R Z7232 u88 88),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u93 Z1486 93),Z5377,(R (R Z7803 u104 104) u118 118),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z5710 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R Z6476 u88 88) u118 118),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z984,Z4420,(R (R Z7345 u28 28) u104 104),Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5459,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z5803,Z2575,Z2575⟩,⟨Z3359,(R Z6638 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R (R Z6858 u104 104) u118 118),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),Z4580,(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z1195 u88 88)⟩,⟨Z1950,Z5558,Z1950,Z1950⟩,⟨Z2817,(R Z6056 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3847,(R Z7090 u118 118),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1384 u28 28),Z4707,(R (R Z7706 u28 28) u104 104),(R Z1384 u28 28)⟩,⟨Z2239,Z5646,Z2239,Z2239⟩,⟨Z2990,Z6280,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4334,(R Z7252 u118 118),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u29 Z1502 29),(R Z5402 u106 106),(R (R (R Z7836 u64 64) u118 118) u128 128),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z5734 u106 106),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3104 u128 128),(R Z6524 u28 28),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1017,Z4448,(R Z7377 u44 44),Z1017⟩,⟨Z1761,Z5478,Z1761,Z1761⟩,⟨(R u113 Z2613 113),(R Z5841 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,(R Z6680 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3701,Z6903,(R u65 Z115 65)⟩,⟨(R Z1224 u8 8),Z4614,(R (R (R Z7617 u44 44) u64 64) u128 128),(R Z1224 u8 8)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5581,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2841,Z6120,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z465 14),Z3879,(R (R Z7153 u44 44) u118 118),(R u14 Z465 14)⟩,⟨Z1407,Z5323,(R (R Z7741 u44 44) u104 104),Z1407⟩,⟨(R u45 Z2302 45),Z5667,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3012,(R (R Z6400 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z906,Z4363,(R (R (R Z7277 u44 44) u64 64) u128 128),Z906⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z5751,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3208 u118 118) u128 128),Z6564,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4490,(R Z7496 u118 118),(R u29 Z1044 29)⟩,⟨Z1819,Z5503,Z1819,Z1819⟩,⟨Z2654,Z5858,Z2654,Z2654⟩,⟨Z3496,(R Z6753 u28 28),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z6811 u44 44),(R u65 Z22 65)⟩,⟨Z1119,Z4530,(R Z7524 u44 44),Z1119⟩,⟨Z1859,Z5527,Z1859,Z1859⟩,⟨Z2679,(R Z5982 u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u72 Z186 72),Z3760,(R (R (R Z6981 u64 64) u88 88) u128 128),(R u72 Z186 72)⟩,⟨Z1327,(R Z4669 u106 106),(R (R (R Z7660 u44 44) u88 88) u104 104),Z1327⟩,⟨(R u109 Z2122 109),Z5607,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2901 49),Z6194,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4276,Z7213,(R u15 Z531 15)⟩,⟨(R Z1465 u76 76),Z5359,(R (R Z7777 u44 44) u118 118),(R Z1465 u76 76)⟩,⟨Z2329,Z5696,Z2329,Z2329⟩,⟨Z3045,(R (R Z6448 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z946,Z4400,(R Z7324 u104 104),Z946⟩,⟨(R (R Z1630 u16 16) u64 64),Z5445,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),Z5782,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R (R Z6610 u104 104) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R (R Z6838 u28 28) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1160,Z4556,(R Z7549 u44 44),Z1160⟩,⟨Z1928,Z5545,Z1928,Z1928⟩,⟨Z2753,Z6020,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z289 72),Z3803,(R (R (R Z7030 u64 64) u118 118) u128 128),(R u72 Z289 72)⟩,⟨Z1355,Z4694,(R (R (R Z7684 u64 64) u88 88) u128 128),Z1355⟩,⟨(R Z2214 u44 44),(R Z5634 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2961,Z6238,Z2961,Z2961⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4314,(R Z7238 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5381,(R (R Z7808 u104 104) u118 118),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z5714,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3082,(R (R (R Z6490 u64 64) u88 88) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z989,Z4430,(R Z7351 u28 28),Z989⟩,⟨Z1723,Z5463,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z5807,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3382,(R (R (R Z6652 u44 44) u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R (R Z6864 u44 44) u118 118),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),Z4588,(R Z7582 u28 28),(R Z1199 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5569 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2821 103),Z6066,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z406,Z3859,(R (R Z7094 u64 64) u128 128),Z406⟩,⟨Z1391,Z4716,(R (R Z7716 u28 28) u44 44),Z1391⟩,⟨Z2274,Z5651,Z2274,Z2274⟩,⟨(R Z2996 u106 106),Z6350,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4343 u106 106),Z7259,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5407,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5738,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6536,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1024,Z4458,(R Z7383 u118 118),Z1024⟩,⟨(R Z1786 u39 39),(R Z5490 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2617 113),(R Z5845 u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,Z6696,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R (R Z6916 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z4619,(R (R Z7633 u28 28) u88 88),(R u29 Z1255 29)⟩,⟨Z2041,Z5585,Z2041,Z2041⟩,⟨Z2847,Z6132,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z475 12),Z3883,(R (R Z7169 u64 64) u128 128),(R u12 Z475 12)⟩,⟨Z1411,Z5328,(R (R (R Z7747 u64 64) u104 104) u128 128),Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5673 u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3023,(R Z6406 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z921,Z4369,(R (R (R Z7286 u64 64) u118 118) u128 128),Z921⟩,⟨(R u29 Z1564 29),Z5426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z5756,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R Z6570 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4495,(R (R Z7501 u28 28) u88 88),(R u93 Z1076 93)⟩,⟨Z1825,Z5508,Z1825,Z1825⟩,⟨Z2662,Z5862,Z2662,Z2662⟩,⟨Z3505,(R Z6757 u44 44),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R Z6819 u88 88),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z4536,Z7528,(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),Z5531,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),Z5992,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R (R Z7000 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R Z1333 u28 28),Z4675,(R (R Z7664 u88 88) u104 104),(R Z1333 u28 28)⟩,⟨Z2156,Z5613,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z6202 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4288 u106 106),Z7217,(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1472 29),(R Z5366 u106 106),(R (R (R Z7790 u64 64) u118 118) u128 128),(R u29 Z1472 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5700,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3049,(R Z6458 u88 88),Z3049,Z3049⟩⟩,⟨⟨Z959,Z4406,(R (R Z7331 u64 64) u128 128),Z959⟩,⟨(R u80 Z1644 80),Z5450,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2531 49),Z5787,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,(R Z6620 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,Z6845,(R u1 Z43 1)⟩,⟨Z1170,(R Z4564 u106 106),Z7555,Z1170⟩,⟨Z1937,Z5549,Z1937,Z1937⟩,⟨Z2791,Z6030,Z2791,Z2791⟩⟩,⟨⟨(R u15 Z314 15),Z3817,(R (R Z7067 u64 64) u128 128),(R u15 Z314 15)⟩,⟨Z1359,Z4699,(R (R Z7690 u28 28) u44 44),Z1359⟩,⟨Z2223,Z5638,Z2223,Z2223⟩,⟨Z2967,Z6256,Z2967,Z2967⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4321,(R Z7242 u28 28),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1494 93),Z5386,(R (R (R Z7817 u64 64) u104 104) u128 128),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5719,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3092,(R Z6500 u28 28),Z3092,Z3092⟩⟩,⟨⟨Z995,Z4435,Z7358,Z995⟩,⟨Z1733,Z5468,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z5811,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3403,Z6660,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z6869 u118 118),(R u1 Z91 1)⟩,⟨Z1205,Z4598,(R (R Z7596 u64 64) u128 128),Z1205⟩,⟨(R (R Z1976 u104 104) u118 118),Z5573,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2828,(R Z6076 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R Z429 u13 13),Z3866,(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z429 u13 13)⟩,⟨Z1396,Z4730,(R (R (R Z7722 u28 28) u64 64) u128 128),Z1396⟩,⟨(R (R Z2291 u76 76) u106 106),Z5657,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3000,Z6362,Z3000,Z3000⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4351,(R (R Z7267 u104 104) u118 118),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5411,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5742,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6544 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1031,Z4468,(R (R Z7396 u64 64) u128 128),Z1031⟩,⟨(R Z1791 u39 39),Z5495,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2646,(R Z5849 u106 106),Z2646,Z2646⟩,⟨Z3464,(R (R Z6710 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,Z6946,(R u65 Z129 65)⟩,⟨(R u29 Z1267 29),(R Z4652 u106 106),(R (R (R Z7638 u28 28) u88 88) u118 118),(R u29 Z1267 29)⟩,⟨(R Z2051 u39 39),Z5592,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2856,Z6148,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3927,(R Z7177 u28 28),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1443,Z5335,(R (R (R Z7753 u44 44) u64 64) u128 128),Z1443⟩,⟨(R u109 Z2316 109),Z5677,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3030,Z6416,Z3030,Z3030⟩⟩,⟨⟨Z925,Z4376,(R Z7309 u28 28),Z925⟩,⟨(R u29 Z1568 29),Z5430,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z5760,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3258 u128 128),(R Z6582 u118 118),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1091,Z4507,(R Z7506 u88 88),Z1091⟩,⟨Z1834,Z5512,Z1834,Z1834⟩,⟨Z2667,Z5866,Z2667,Z2667⟩,⟨Z3521,(R Z6771 u104 104),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37196 ok37196)
