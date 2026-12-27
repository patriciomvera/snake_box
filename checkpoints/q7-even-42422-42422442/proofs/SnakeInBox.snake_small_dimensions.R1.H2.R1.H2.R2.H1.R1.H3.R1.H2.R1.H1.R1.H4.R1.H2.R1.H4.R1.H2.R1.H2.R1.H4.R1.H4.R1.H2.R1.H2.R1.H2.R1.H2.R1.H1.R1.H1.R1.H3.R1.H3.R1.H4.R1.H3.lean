import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s38673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 963880277192015939) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 963857187447930910) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 140753998405750) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40133315338247) (lf 3506559) (lf 40133315338247) (lf 40133315338247)) (node (lf 127004935774343) (lf 6641602564839673528336) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503909063) (lf 8855401020266358947884) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 7969732108252646506510) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603766799) (lf 711654507528044572) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674252) (lf 7084324427007554584600) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271052884049936) (lf 882790748243132424) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7852433461) (lf 118760409858116) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 1080956280485314600) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447589) (lf 783712102706954268) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509721) (lf 13288128539) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162383) (lf 8560262128882793775160) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 103364630364300) (lf 1080981571400237142) (lf 103364630364300) (lf 103364630364300)) (node (lf 1548445) (lf 783718699776720936) (lf 1548445) (lf 1548445)) (node (lf 15906676901) (lf 7969741112153366380552) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111943) (lf 864770297789153296) (lf 110512261111943) (lf 110512261111943)) (node (lf 2751766537) (lf 810727103401459728) (lf 2751766537) (lf 2751766537)) (node (lf 44535120437257) (lf 963865983540953134) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 9002758786880050085908) (lf 1941733) (lf 1941733))) (node (node (lf 11745222795) (lf 900805692213452828) (lf 11745222795) (lf 11745222795)) (node (lf 855780147877691534) (lf 7896017195049270280216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400518164) (lf 882790748511567884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815065) (lf 16509747280) (lf 7986815065) (lf 7986815065))) (node (node (lf 10256777027746147745798) (lf 1008900885470511148) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 7896107269240841109532) (lf 12416508055) (lf 12416508055)) (node (lf 6510321749) (lf 1044925283906158628) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 140750776565830) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 8855121781696298680336) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 8855337967672552390696) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 1153040260990173192) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 734172511369134104) (lf 1138699) (lf 1138699)) (node (lf 128105521160357) (lf 8265105194513416765456) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 1080962874132299828) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 8781388851895389683734) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 878296495940796446) (lf 5435957257) (lf 5435957257)) (node (lf 4362444841) (lf 8855401009271242670104) (lf 4362444841) (lf 4362444841)) (node (lf 118211661586583) (lf 972862741193359374) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181868220) (lf 17181884534) (lf 17181868220) (lf 17181868220))) (node (node (lf 14429642887) (lf 963865988708352046) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 8264898036627138740254) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 101165472284728) (lf 1843297) (lf 1843297)) (lf 3227943))) (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 7084261372214724771856) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868501719538221060) (lf 7896017206044386557996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404841) (lf 6051198666989325418510) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731940491) (lf 864774695835664408) (lf 9731940491) (lf 9731940491)) (node (lf 15771984011) (lf 6641539518842936737816) (lf 15771984011) (lf 15771984011)) (node (lf 1933452) (lf 1080973869248577608) (lf 1933452) (lf 1933452)) (node (lf 141303419347177) (lf 118758396592166) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 1008895937332641822) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 7379454319987958022172) (lf 16308936883) (lf 16308936883)) (node (lf 6510288983) (lf 10403102742) (lf 6510288983) (lf 6510288983)) (node (lf 3227907) (lf 8707755005684329529380) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028832560971784) (lf 900825483422752832) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516157) (lf 8855220868584682405918) (lf 516157) (lf 516157)) (node (lf 876647) (lf 1071965573368102982) (lf 876647) (lf 876647)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 1080973874818842696) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 8855401012569777553438) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926016521) (lf 878287698908119056) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 7895981161854204739600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 7896017207143898185774) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639371844329750628) (lf 90169885884436) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9961448974183116652550) (lf 878294296783290396) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154468879) (lf 8264916047727113371672) (lf 3154468879) (lf 3154468879)) (node (lf 16309215443) (lf 1044920334828765192) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 17181474884) (lf 2023543) (lf 2023543))) (node (node (lf 810733705035423890) (lf 810742501865848876) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702591025317) (lf 7084360458003596869660) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866687640) (lf 14496784472) (lf 123159866687640) (lf 123159866687640)) (node (lf 3277077) (lf 9002902928456405270596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399822) (lf 1080987068958376032) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532543) (lf 7084360464600666636328) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 8560117987306438590472) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 79170474893328) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 7379562399781945344016) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 8855401021365870575662) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 90170020102166) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 85767544659996) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664227982) (lf 864774696976515096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 1044920335097200652) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597305) (lf 130856380121176) (lf 7852597305) (lf 7852597305))) (node (node (lf 87421443301511) (lf 1080958476085649452) (lf 87421443301511) (lf 87421443301511)) (node (lf 16577257623) (lf 1008892084881096732) (lf 16577257623) (lf 16577257623)) (node (lf 6510338135) (lf 140748495478820) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 1071975465952673872) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 6420169578360718196752) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 8855401018067335692328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 6051207673089068548108) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 756694357796782104) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468516) (lf 6198808653873847435288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906121) (lf 900825484228100160) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211053) (lf 107763145932836) (lf 7584211053) (lf 7584211053))) (node (node (lf 79724123619464) (lf 864777994370547742) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583834157) (lf 6420178592157042720796) (lf 7583834157) (lf 7583834157)) (node (lf 9076798002144061571270) (lf 140747891392526) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652350) (lf 8560036937906308562980) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 31337759301653) (lf 1008901980485607470) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825541145) (lf 7084324430306089467934) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457348696) (lf 1098979474550980664) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 8264852992934283558928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495621) (lf 864785692092792876) (lf 13490495621) (lf 13490495621)) (node (lf 132506789159081) (lf 101164599672846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 86321394720901) (lf 83568521404440) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020201997) (lf 7895918115857467949080) (lf 3020201997) (lf 3020201997)) (node (lf 16040648847) (lf 1008923970718318676) (lf 16040648847) (lf 16040648847)) (node (lf 140753663541480) (lf 17181229094) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 46731190542357) (lf 1080971123556745246) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 8855193845887406506012) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 891797948437413910) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 8560262117887677497380) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462601) (lf 107215269298240) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 7896017198347805163550) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990885) (lf 118757658394704) (lf 1990885) (lf 1990885)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 10478020865789331144716) (lf 123151745450051) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 7084324435803647606824) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 108860778528776) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605869319544422404) (lf 756694357259911184) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 7084333429808762830864) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 864786791604420654) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941739) (lf 127553281785876) (lf 1941739) (lf 1941739))) (node (node (lf 87420906365063) (lf 783715955829489692) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049777679) (lf 7379481339386699038744) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 140747891343368) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896983) (lf 134153707094086) (lf 7986896983) (lf 7986896983))) (node (node (lf 1237015) (lf 900814494413422636) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8264952078723155656732) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 16375832692) (lf 778333) (lf 778333)) (node (lf 3293463) (lf 140750642348100) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 999903581552459926) (lf 6346364587667236257808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581247) (lf 8855247895680004816936) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 8560172030501967134728) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 1008885487810928656) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999369) (lf 8855301925681393827856) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 7896071253637961613364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960495) (lf 135249997512726) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973581) (lf 963877533110681628) (lf 1140973581) (lf 1140973581)) (node (lf 3154485265) (lf 900803493995544600) (lf 3154485265) (lf 3154485265)) (node (lf 103367511432038939215151126) (lf 140747891376140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862694456) (lf 134155988795496) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118207768879239) (lf 878300895061114926) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107986675349635222) (lf 8855446047466539712540) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6376054815) (lf 972868789379727398) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 1071986461069115472) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 702640712344371216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 7379481350381815316524) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 9395896332) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 878296495538143256) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044936279962452104) (lf 7084252369413516525592) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 963875879145603136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722695761) (lf 127554355527716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1204243) (lf 900806791725080606) (lf 1204243) (lf 1204243)) (node (lf 7583637521) (lf 711654508668895260) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061472918) (lf 747682760227078164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952545) (lf 7305793448880598712356) (lf 17248952545) (lf 17248952545))) (node (node (lf 48932092846103) (lf 864790095440904244) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953526441) (lf 8264916051025648255006) (lf 12953526441) (lf 12953526441)) (node (lf 141302345490649) (lf 1044942876092203076) (lf 141302345490649) (lf 141302345490649)) (lf 3277107))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 10847144907794660253730) (lf 6641584550441164013584) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12027736550504451858498) (lf 900814489111822380) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1049465172316979368) (lf 127552879132686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537279629) (lf 1008889885857439768) (lf 10537279629) (lf 10537279629)) (node (lf 130303739125925) (lf 6641584554839210524696) (lf 130303739125925) (lf 130303739125925)) (node (lf 15973531790) (lf 698134917183275016) (lf 15973531790) (lf 15973531790)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 878300894658461736) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 7379472334386467536924) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 1071941933532561430) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 8560118003799113007142) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 1008911880586788928) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 864777995511398430) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 17181139024) (lf 1990887) (lf 1990887)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 131954482479188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 8264916056523206393896) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 134149546344456) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454791) (lf 878296495001272336) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174537) (lf 8264925050528321617936) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 900815588623450158) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057823917) (lf 7969732111551181389844) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671497359) (lf 864780749122306076) (lf 10671497359) (lf 10671497359)) (node (lf 105015105872015) (lf 8855220865286147522584) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632900) (lf 10403020812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259798) (lf 15570108496) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836387863) (lf 94563637682220) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7896071240443822080028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 828752501791981604) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 1153040265016705092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 7379382255796850196496) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 8855301938875533361192) (lf 1564831) (lf 1564831)) (node (lf 7986798631) (lf 972852292208951304) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379454313395251101828) (lf 1080943082922598416) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 8855337954478412857360) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 8265042163909842763828) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507192090799) (lf 7231862349700968775702) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957263) (lf 1080953531236483100) (lf 5435957263) (lf 5435957263)) (node (lf 7583686697) (lf 963853888913047576) (lf 7583686697) (lf 7583686697)) (node (lf 122610110881943) (lf 747682759824424974) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248919741) (lf 17181802604) (lf 17248919741) (lf 17248919741))) (node (node (lf 14429642899) (lf 878307492130979886) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 7084306415907579953182) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 1107976778201088038) (lf 15101321375) (lf 15101321375)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3244399) (lf 2617319431) (lf 2617319431)) (node (lf 95119098552453) (lf 6198817656675055681552) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 8855220876281263800364) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 135249326424076) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 80999653353768227677749252) (lf 810737553325326360) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 8264843990133075312664) (lf 11611234443) (lf 11611234443)) (node (lf 15906414733) (lf 8855401031261475225664) (lf 15906414733) (lf 15906414733)) (node (lf 13577312605488510992464) (lf 135250937036836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 107212987596830) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 6346436651858344083484) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603593) (lf 85222083919892) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 9002893903664964468772) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846089) (lf 1008905283517022260) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 7379481342685233922078) (lf 106115288703129) (lf 106115288703129)) (node (lf 17181712606) (lf 140750642962500) (lf 17181712606) (lf 17181712606)) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 11745435815) (lf 7895963147455695224848) (lf 11745435815) (lf 11745435815)) (node (lf 14430052551) (lf 963864884029325356) (lf 14430052551) (lf 14430052551)) (node (lf 7315742795) (lf 6125057700878335901710) (lf 7315742795) (lf 7315742795))) (node (node (lf 11611119757) (lf 1080953530968047640) (lf 11611119757) (lf 11611119757)) (node (lf 130304812884109) (lf 8264898033328603856920) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750363153) (lf 10402988040) (lf 53331750363153) (lf 53331750363153)) (node (lf 1108019665060905138) (lf 135252279214136) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516071190675) (lf 963877533915988008) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 8855211860285916020764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287234073) (lf 11141341222) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 1153049059096592422) (lf 3326217) (lf 3326217))) (node (node (lf 972861642219094152) (lf 1080969471201927232) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 900806792530427934) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 1108013062084804712) (lf 1925315) (lf 1925315)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 237595) (lf 963880284506996808) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 1008893184392724510) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 76974940848136) (lf 7315726437) (lf 7315726437))) (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745419399) (lf 7084324422609508073488) (lf 11745419399) (lf 11745419399)) (node (lf 14430036103) (lf 8855446056262632734764) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 8560027918612425900046) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 878288799225069596) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 7379472332187444281368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078722576) (lf 891797947497889800) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16443662517) (lf 127556503011396) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 783720896249823267) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447573) (lf 7895990175650529263644) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441666201) (lf 13288824902) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211535) (lf 891820483728162884) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 846763051944411276) (lf 1080987063388209187) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 7895990182247599030312) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 7231952413996934955016) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 878307490117713936) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766629) (lf 7896017190651223769104) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745221) (lf 1008901980485746734) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 8781478922788425629716) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911367) (lf 900827138327379996) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 8264952076524132401176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 891797947766325260) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 2097232) (lf 7986815033) (lf 7986815033))) (node (node (lf 10256777031044682629126) (lf 1008913530458210348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577405095) (lf 8265042150715703230492) (lf 16577405095) (lf 16577405095)) (node (lf 6510321693) (lf 1071946881670430756) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 1153040265150922822) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 5829873768000938803216) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 1008898681950863400) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 78074720927756) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 702645109250031640) (lf 1006739467) (lf 1006739467)) (node (lf 128104447385737) (lf 8855401004873196158992) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 8265105214304626065460) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911023) (lf 1153040261929697302) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 810737553727979550) (lf 79724190736521) (lf 79724190736521)) (node (lf 3020234769) (lf 8855446045267516456984) (lf 3020234769) (lf 3020234769)) (node (lf 135804653068487) (lf 1044920335231418382) (lf 135804653068487) (lf 135804653068487)) (node (lf 17181802684) (lf 6789149506826970382372) (lf 17181802684) (lf 17181802684))) (node (node (lf 7895918115861830975622) (lf 963865983540813870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 8855193846986918133790) (lf 3825639449) (lf 3825639449)) (node (lf 53332555800657) (lf 972878684984377400) (lf 53332555800657) (lf 53332555800657)) (lf 3309863))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (node (lf 6641602578041397330052) (lf 7379409277394614468624) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 8264952087519248678956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608430249) (lf 6051207674188580175886) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293049483) (lf 878307490654584856) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 7084261376612771282968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15839297676) (lf 8265105225299742343240) (lf 15839297676) (lf 15839297676)) (node (lf 1153054011731837160) (lf 127554489745446) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 29139004465171) (lf 1008893184392585246) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 756690504942682140) (lf 1466515) (lf 1466515)) (node (lf 53332287348761) (lf 738675561106538518) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 9002902910864219226148) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 1098987171132375110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (node (lf 1269907) (lf 117658683621460) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 8855446048566051340318) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 91268592222216) (lf 7315693637) (lf 7315693637))) (node (node (lf 79790579942186610048679940) (lf 734173610343907344) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 8264916043329066860560) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 8264952088618760306734) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429734148749317144620) (lf 101165002326036) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87420906365067) (lf 774708756574732316) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154436111) (lf 8855211858086892765208) (lf 3154436111) (lf 3154436111)) (node (lf 14430134419) (lf 1071941932593037320) (lf 14430134419) (lf 14430134419)) (node (lf 974963) (lf 13288210502) (lf 974963) (lf 974963))) (node (node (lf 810731505810817156) (lf 878300894926897196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 7379508363183486566428) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 15570526312) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162391) (lf 1153030369411907652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 5756068777307456864272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 7379508369780556333096) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 7305793433487435923464) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 107212048072720) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825541129) (lf 864770298930003984) (lf 3825541129) (lf 3825541129)) (node (lf 48933703852041) (lf 8855446057362144362542) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211051) (lf 101165136543766) (lf 7584211051) (lf 7584211051))) (node (node (lf 6420178585566483398790) (lf 107212853379100) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 7896071238244798824472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1071941932861472780) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852466233) (lf 134154915053656) (lf 7852466233) (lf 7852466233))) (node (node (lf 10671562903) (lf 1080971124496269356) (lf 10671562903) (lf 10671562903)) (node (lf 855785096216887446) (lf 1080949679992766492) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 794719) (lf 882796796832153638) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 140751984590928) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 6641530507245635469328) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922748) (lf 8855446054063609479208) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 90169349013516) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 878294296514854936) (lf 11476787339) (lf 11476787339)) (node (lf 1044928033423917192) (lf 6346382606463792283672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258756) (lf 7896107289032050409536) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856913489) (lf 108862657576996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731948684) (lf 878307491057238046) (lf 9731948684) (lf 9731948684)) (node (lf 7583670289) (lf 6641539521041959993372) (lf 7583670289) (lf 7583670289)) (node (lf 8191327264458147414166) (lf 698140415546802196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640521278) (lf 7305739405685070168100) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526453) (lf 7379472335485979164702) (lf 12953526453) (lf 12953526453)) (node (lf 1585320401457348688) (lf 891820488761327684) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 8855148803294062952464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 7896071249239915102252) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080992019110461640) (lf 108861181181966) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743109) (lf 107212584943640) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315234853) (lf 8264852997332330070040) (lf 7315234853) (lf 7315234853)) (node (lf 16040845455) (lf 1080981565829988436) (lf 16040845455) (lf 16040845455)) (node (lf 7986913395) (lf 108863999754296) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 774711505823563816) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 6420241642551826022428) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332425) (lf 85222218137622) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 8707836070477622345764) (lf 3514795) (lf 3514795))) (node (node (lf 119307280507017) (lf 963875884313002048) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 8264952079822667284510) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 127553751547984) (lf 1876163) (lf 1876163)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 10478164980977407000588) (lf 123158389325908) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 7379472340983537303592) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 9127460872) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869320014209030) (lf 878294295977984016) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3825541159) (lf 7379481334988652527632) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874311) (lf 7896071250339426730030) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 134150351650836) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387271) (lf 783712101566103580) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 783709903683698712) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 698136016963354636) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 135253218738246) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044108140563) (lf 900814488306475052) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 8855247889082935050268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 16510050422) (lf 761939) (lf 761939)) (node (lf 3375385) (lf 8560262135479863541828) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552459918) (lf 6420151563962208682000) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 864783493069537320) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 891787498379329544) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261243017) (lf 1008895936393117712) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168335525) (lf 900799095949033488) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135164195684672269221896) (lf 8265006135112823734324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927727) (lf 17181098006) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898509) (lf 1008895937198424092) (lf 44531361898509) (lf 44531361898509)) (node (lf 7583686701) (lf 7896107267041817853976) (lf 7583686701) (lf 7583686701)) (node (lf 119311441748167) (lf 698140415144149006) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338057388088) (lf 135255500439656) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14429659287) (lf 864786790262095907) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287171734) (lf 6346436652957855711262) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 778271) (lf 1044926383417786406) (lf 778271) (lf 778271)) (node (lf 3195173) (lf 8781713156148537688168) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 7895909104260166680592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 783720898799976492) (lf 581699) (lf 581699)) (node (lf 7584161895) (lf 118756651761676) (lf 7584161895) (lf 7584161895))) (node (node (lf 24740957888523) (lf 783715955561054232) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485291) (lf 7379400274593406222360) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874296258696) (lf 1008911876090396736) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584194665) (lf 129753378816036) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675923) (lf 900827138461597726) (lf 1543675923) (lf 1543675923)) (node (lf 7583834129) (lf 7895918118056491204636) (lf 7583834129) (lf 7583834129)) (node (lf 9076798001593970114710) (lf 828747553519894548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248952513) (lf 7969876235535350530084) (lf 17248952513) (lf 17248952513))) (node (node (lf 31337759285257) (lf 878307492533633076) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 8855211861385427648542) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 1071964473856475204) (lf 140752589668568) (lf 140752589668568)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 7084306408210998558736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 7896107278036934131756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110232232) (lf 130851414065166) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11611021453) (lf 1008895936929988632) (lf 11611021453) (lf 11611021453)) (node (lf 103915460010125) (lf 7084306412609045069848) (lf 103915460010125) (lf 103915460010125)) (node (lf 15973728398) (lf 698136016694919176) (lf 15973728398) (lf 15973728398)) (node (lf 16577880275) (lf 129754720993336) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 864783498371137576) (lf 46732801122309) (lf 46732801122309)) (node (lf 64325255864341) (lf 774704903452196892) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972287513) (lf 1098963531296833558) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 7969876236634862157862) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007061) (lf 1008911876090257472) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 7896071241543333707806) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1044953871208480856) (lf 1892547) (lf 1892547)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 103914386137229) (lf 1008923970718318659) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548469) (lf 8855211866882985787432) (lf 1548469) (lf 1548469)) (node (lf 15638241445) (lf 135249057988616) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499207) (lf 783715955024183312) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999399) (lf 8855220860888101011472) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 7896107279136445759534) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974509) (lf 8560027921910960783380) (lf 1974509) (lf 1974509))) (node (node (lf 11745239183) (lf 864776894858919964) (lf 11745239183) (lf 11745239183)) (node (lf 131404458746023) (lf 7084360455804573614104) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762089264516544363790356) (lf 738675560435449868) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913385) (lf 15838576720) (lf 7986913385) (lf 7986913385))) (node (node (lf 47830836371475) (lf 963864889196724268) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416606375) (lf 8265006121918684200988) (lf 12416606375) (lf 12416606375)) (node (lf 1826971) (lf 882795697320525860) (lf 1826971) (lf 1826971)) (node (lf 3522841) (lf 9003056050843736145988) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 684626313834856464) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 900812290088566824) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 1044909887320621064) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793297612932) (lf 1080953530431176720) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160359) (lf 963849490866536464) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 8855337974269622157364) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 7305649325995941199894) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 1080949679992627228) (lf 1140957193) (lf 1140957193)) (node (lf 4362461201) (lf 1008889885857841176) (lf 4362461201) (lf 4362461201)) (node (lf 135804250415303) (lf 882790748645785614) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443613373) (lf 135255903092846) (lf 16443613373) (lf 16443613373))) (node (node (lf 10671546503) (lf 900815593925050414) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542169) (lf 7379454321087469649950) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 140748629696550) (lf 1827031) (lf 1827031)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 6346391609265000529936) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7084360466799689891884) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 17181016076) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887652990688889487364) (lf 810731500307120152) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 8855139800492854706200) (lf 15772000427) (lf 15772000427)) (node (lf 1933508) (lf 8855446067257749012544) (lf 1933508) (lf 1933508)) (node (lf 132507192107241) (lf 17181212708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 963859941058854942) (lf 14161191059) (lf 14161191059)) (node (lf 11289920812058490978322) (lf 6420223628153316507676) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5973401685) (lf 972862741596012564) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 1153029267752779812) (lf 3187075) (lf 3187075))) (node (node (lf 10330573011789929414664) (lf 1008905279020490804) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101716973658265) (lf 783713202218582046) (lf 101716973658265) (lf 101716973658265)) (node (lf 17181712600) (lf 108862053679174) (lf 17181712600) (lf 17181712600)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 127005338443943) (lf 8264898028930557345808) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503794375) (lf 1008900880974118956) (lf 15503794375) (lf 15503794375)) (node (lf 7449960523) (lf 6789140487533087719438) (lf 7449960523) (lf 7449960523))) (node (node (lf 6346382602072256233604) (lf 1080947480969371672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 8855193843688383250456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843385361) (lf 738675560167014408) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 17181376568) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 1008898686447255592) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 6641611578635998052380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288921) (lf 12349300792) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 7305793459875714990136) (lf 3178765) (lf 3178765))) (node (node (lf 972878684850667668) (lf 1080971125838446656) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 7896107270340352737310) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 1099009161364930670) (lf 1925283) (lf 1925283)) (lf 3162439))))) (node (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 253979) (lf 1008916274136809539) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 1080950779504394270) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 9076428662987640897544) (lf 7852597349) (lf 7852597349))) (node (node (lf 22541666230281) (lf 734170311808974864) (lf 22541666230281) (lf 22541666230281)) (node (lf 15503581351) (lf 7379472327789397770256) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 7084360467899201519662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130857723322538) (lf 9002749776382260445198) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 25840603750407) (lf 756694358065217564) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877763625100) (lf 774702704428941336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 85221278613512) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 134153572876356) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 783720904101576748) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859493557) (lf 8264925057125391384604) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709622395033) (lf 1269840) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244303) (lf 7969885260326791331908) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (node (lf 1302559) (lf 1080987066810892384) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 8264925063722461151272) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 7305739390291907379208) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454789) (lf 900827137522073616) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833158153) (lf 8264952072126085890064) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 1080959575597416494) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 972858889278717972) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480967) (lf 85767544397852) (lf 10671480967) (lf 10671480967)) (node (lf 1071952929991475342) (lf 8855247886883911794712) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 85221547048972) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 127557845188696) (lf 7986683961) (lf 7986683961))) (node (node (lf 10268893331) (lf 1080958476085461027) (lf 10268893331) (lf 10268893331)) (node (lf 16577405079) (lf 8855337961075482624028) (lf 16577405079) (lf 16577405079)) (node (lf 6241820701) (lf 1098968479434702884) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 1044953867785797712) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 6198808649475800924176) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 1080956277062533160) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 81373255860236) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 878287699444989976) (lf 5033287691) (lf 5033287691)) (node (lf 128105521160329) (lf 8855446040869469945872) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 8855401024664405458996) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080995317913796782) (lf 91270471270436) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724123619464) (lf 810734798842003486) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583670313) (lf 6198817663272125448220) (lf 7583670313) (lf 7583670313)) (node (lf 122609976533143) (lf 1071941932995690510) (lf 122609976533143) (lf 122609976533143)) (node (lf 16376496316) (lf 7305658340891777351716) (lf 16376496316) (lf 16376496316))) (node (node (lf 1253401) (lf 963877534318641198) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 6420241643651337650206) (lf 4362543145) (lf 4362543145)) (node (lf 12986944728738600517712) (lf 1044936279022436408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326247))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 711647911599128592) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 8855247897879028072492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 90169483231246) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246859) (lf 900803493190197272) (lf 10537246859) (lf 10537246859)) (node (lf 1417261) (lf 7379409281792660979736) (lf 1417261) (lf 1417261)) (node (lf 16040845511) (lf 8855401035659521736776) (lf 16040845511) (lf 16040845511)) (node (lf 132507124990184) (lf 134151559610406) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190509587) (lf 1008913529518686238) (lf 46731190509587) (lf 46731190509587)) (node (lf 1990835) (lf 7895963154052764991516) (lf 1990835) (lf 1990835)) (node (lf 5973401673) (lf 747682760361295894) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 9076689887159191650340) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 105558753935395) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 7379508364282998194206) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 1107994370387132486) (lf 1892581) (lf 1892581)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 1269899) (lf 117653516222531) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 6420241649148895789096) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 101164197019656) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760533807327459983364) (lf 711647910458277904) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782949) (lf 8855211853688846254096) (lf 2751782949) (lf 2751782949)) (node (lf 57729259987013) (lf 8855247898978539700270) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177963) (lf 107762072190996) (lf 16175177963) (lf 16175177963))) (node (node (lf 96216999387275) (lf 774704902311346204) (lf 96216999387275) (lf 96216999387275)) (node (lf 7449468967) (lf 6641611576436974796824) (lf 7449468967) (lf 7449468967)) (node (lf 16309182611) (lf 1098963530357309448) (lf 16309182611) (lf 16309182611)) (node (lf 974951) (lf 118760544075846) (lf 974951) (lf 974951))) (node (node (lf 810733704834072708) (lf 864785697394393132) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322458773) (lf 810733700471226396) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 15838961772) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211543) (lf 972885277557784644) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 855771350710796430) (lf 5829855753602429288464) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 810740297540993064) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 882780299124572168) (lf 7986815079) (lf 7986815079))) (node (node (lf 92919001391241) (lf 963849490866397200) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046897705) (lf 7896071233846752313360) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874249) (lf 7379562419573154644020) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211047) (lf 108861718052886) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 963859940924637212) (lf 1187857) (lf 1187857)) (node (lf 3154485289) (lf 8265006119719660945432) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038939215151174) (lf 1098963530625744908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7047159865) (lf 135254426697816) (lf 7047159865) (lf 7047159865))) (node (node (lf 118208171548823) (lf 810743593928343587) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974287270054) (lf 8265105201110486532124) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510338079) (lf 891803996086911014) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 1062977062656868432) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 7084252365015470014480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 6641611587432091074604) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 91268860657676) (lf 16577781927) (lf 16577781927))) (node (node (lf 765696608578928779) (lf 774708756306296856) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8560118005452542083208) (lf 6420169582758764707864) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 972888033719779464) (lf 8265042170506912530496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211049) (lf 11006509092) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731948680) (lf 900806791724818462) (lf 9731948680) (lf 9731948680)) (node (lf 4362412049) (lf 7084261378811794538524) (lf 4362412049) (lf 4362412049)) (node (lf 9076798002144061571222) (lf 10403086356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014103650366) (lf 7969822192339821985828) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31337759301641) (lf 1080959579020197934) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622761) (lf 774706002963824670) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457315920) (lf 107762542051396) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 6346436645261274316816) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 8265006130714777223212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461608) (lf 9530114062) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731940485) (lf 963853888912908312) (lf 9731940485) (lf 9731940485)) (node (lf 7315234829) (lf 8855148807692109463576) (lf 7315234829) (lf 7315234829)) (node (lf 15973728454) (lf 1080987063388209236) (lf 15973728454) (lf 15973728454)) (node (lf 16577896691) (lf 12348686392) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004465157) (lf 878296496611885096) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579221) (lf 6641602571436743295004) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 972862741730230294) (lf 6510288981) (lf 6510288981)) (node (lf 3547567) (lf 9076770951952484466724) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007063) (lf 963875879145463872) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 8855247890182446678046) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 130852286480464) (lf 1876131) (lf 1876131)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606868) (lf 131948912214051) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581245) (lf 774711500521963560) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 118756383326216) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209028) (lf 774708755769425936) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 2751782921) (lf 783705505637187600) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453641) (lf 8265006131814288850990) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 135249863294996) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 878297595318222876) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 7895990173451506008088) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 698139315498287116) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 17181491270) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830433718291) (lf 900827139401121836) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 7379562406379015110684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778323) (lf 2097307) (lf 778323) (lf 778323)) (node (lf 3408153) (lf 8707836088069808390212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 6641512492847125954576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7896071247040891846696) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 7969885227341442498568) (lf 7449927719) (lf 7449927719))) (node (node (lf 6198790635083801870468) (lf 1008885487811190800) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 7896107262643771342864) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 8855301945472603127860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503521126143666995246) (lf 6125057705276382412822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140973577) (lf 1008892084880957468) (lf 1140973577) (lf 1140973577)) (node (lf 4362461225) (lf 8265042148516679974936) (lf 4362461225) (lf 4362461225)) (node (lf 119311441748119) (lf 10403037198) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693417238545760312) (lf 17181769832) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671546515) (lf 864786796906020910) (lf 10671546515) (lf 10671546515)) (node (lf 1107989973884518550) (lf 6420223629252828135454) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101321431) (lf 1071947981182058534) (lf 15101321431) (lf 15101321431)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 8264843985735028801552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 7895990184446622285868) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 129751768203276) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957921293) (lf 783709902542848024) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 702645110390882328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296242312) (lf 1080969471202066496) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584194641) (lf 130852890460196) (lf 7584194641) (lf 7584194641))) (node (node (lf 3422740499) (lf 89620801552414) (lf 3422740499) (lf 3422740499)) (node (lf 11216124825265393434640) (lf 8264852999531353325596) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1777753) (lf 882790749048438804) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 8560172045895129923620) (lf 17248821441) (lf 17248821441))) (node (node (lf 48929945329673) (lf 900818886352986164) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416524441) (lf 6641611579735509680158) (lf 12416524441) (lf 12416524441)) (node (lf 15101313240) (lf 1098986071620747332) (lf 15101313240) (lf 15101313240)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 10847144904496058220550) (lf 7379454313390888255504) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12027736542807803314182) (lf 8265042159511796252716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1080992018976014504) (lf 134149948997646) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10537246853) (lf 1008889885857701912) (lf 10537246853) (lf 10537246853)) (node (lf 130304812884133) (lf 7379454317788934766616) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783495310) (lf 698139315229851656) (lf 130856783495310) (lf 130856783495310)) (node (lf 16577880243) (lf 130854232637496) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 878307491728326696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 7895981168451274506268) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 140747891458070) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 972868784883367974) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007049) (lf 1008913531800387648) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 8265006123018195828766) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 1071975468972752984) (lf 1892515) (lf 1892515)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 86321998758028) (lf 1008923977362178134) (lf 86321998758028) (lf 86321998758028)) (node (lf 12684992669) (lf 7084333443002902364200) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 17180983304) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325703) (lf 878297594512916496) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 7084360451406527102992) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 8265042160611307880494) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 9002749779680795328532) (lf 16175177901) (lf 16175177901))) (node (node (lf 96217938911371) (lf 878307490923020316) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 7379508360984463310872) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 747682759690207244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913369) (lf 15972810832) (lf 7986913369) (lf 7986913369))) (node (node (lf 47830836371463) (lf 963864884029186092) (lf 47830836371463) (lf 47830836371463)) (node (lf 16577405107) (lf 8855301932278463594524) (lf 16577405107) (lf 16577405107)) (node (lf 1728667) (lf 891802896575283236) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 9076843027138708570180) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 7895891089861657165840) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 7896107275837910876200) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 140746615816200) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399558) (lf 1080943082922860560) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 1008885487811330064) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 963869282075836468) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507192058031) (lf 7969732112650693017622) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361882121) (lf 756694358199435294) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583834159) (lf 1080947480969510936) (lf 7583834159) (lf 7583834159)) (node (lf 119311441649815) (lf 891797947900542990) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181868268) (lf 17181818990) (lf 17181868268) (lf 17181868268))) (node (node (lf 118208171532423) (lf 95668451049518) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543157) (lf 756691604454309918) (lf 4362543157) (lf 4362543157)) (node (lf 14967038111) (lf 882806692436803640) (lf 14967038111) (lf 14967038111)) (lf 3162407))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063557) (lf 6420178585559972954128) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 7379508371979579588652) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 738667310071709708) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 86321394720907) (lf 878300893584719896) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745452171) (lf 6346391613663047041048) (lf 11745452171) (lf 11745452171)) (node (lf 1605772) (lf 963880277192114248) (lf 1605772) (lf 1605772)) (node (lf 141303419363565) (lf 101166210285606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14161207443) (lf 963857187447791646) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 6641584557038233780252) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 1044920335634071572) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 7969885242734605287460) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988180) (lf 1008913530995081268) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288604825) (lf 7895990176750040891422) (lf 106115288604825) (lf 106115288604825)) (node (lf 843877) (lf 972886381565771846) (lf 843877) (lf 843877)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 8855193839290336739344) (lf 11342766215) (lf 11342766215)) (node (lf 13490512007) (lf 1080958476085788716) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 7231862345302922264590) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 1080971123154092056) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674276) (lf 6420241640352802766872) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192721) (lf 747682759421771784) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679221) (lf 108864805060676) (lf 7852679221) (lf 7852679221))) (node (node (lf 86321931657349) (lf 1008898681950724136) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573477) (lf 7084333436405832597532) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 13153894427) (lf 5973286937) (lf 5973286937)) (node (lf 3195149) (lf 8560172056890246201400) (lf 3195149) (lf 3195149))) (node (node (lf 7969822186296669536392) (lf 109956800512067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 8265042151815214858270) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 1108016360619688046) (lf 1990851) (lf 1990851)) (lf 3211591))))) (node (node (node (node (node (lf 155659) (lf 3375433) (lf 155659) (lf 155659)) (node (lf 1286299) (lf 1008916280780783688) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 8265105202209998159902) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 78074452492296) (lf 7047258181) (lf 7047258181))) (node (node (lf 40133852274697) (lf 878285499884830736) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503515783) (lf 774698306382430224) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 810743596075876398) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1153040261392826382) (lf 1941613) (lf 1941613))) (node (node (lf 9961376916589078724614) (lf 756690503801831452) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1433647) (lf 7895981166252251250712) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 972862740790706184) (lf 5839167571) (lf 5839167571)) (node (lf 134706416615604) (lf 135253084520516) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 702645114753925252) (lf 878297596391964716) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973625493) (lf 8855220867485170778140) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 14496235547) (lf 123159866687688) (lf 123159866687688)) (node (lf 3293455) (lf 8560181070686570725444) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 1080987063388209219) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 8855220874082240544808) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 7969822176946659196936) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 89619862028304) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 8855247882485865283600) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 8265105211006091182126) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941677) (lf 9076770943156391444500) (lf 1941677) (lf 1941677))) (node (node (lf 11745222791) (lf 89620667334684) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 7379562404179991855128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 972862741059141644) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597337) (lf 129756868477016) (lf 7852597337) (lf 7852597337))) (node (node (lf 118207768879251) (lf 1080958479508570156) (lf 118207768879251) (lf 118207768879251)) (node (lf 12013854871) (lf 963856087936303132) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 1107975678689460260) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 1062968266563715152) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 6346382602065745772560) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 8265105207707556298792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 7969660049559096819724) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 711652308504789016) (lf 9597722763) (lf 9597722763)) (node (lf 828755251310133384) (lf 5829873772398985314328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 8855446060660679245876) (lf 128106595131529) (lf 128106595131529)) (node (lf 1974385) (lf 101166076067876) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 864780749256523806) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362444817) (lf 6346391615862070296604) (lf 4362444817) (lf 4362444817)) (node (lf 135804116066455) (lf 1107970730014720014) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 7969741127546529169444) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 6641602572536254922782) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 1071957876786708536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 7895918111459421437968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369576645) (lf 7379562415175108132908) (lf 15369576645) (lf 15369576645)) (node (lf 128108474212521) (lf 91268994875406) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11610988683) (lf 900827138058944536) (lf 11610988683) (lf 11610988683)) (node (lf 3020251149) (lf 711652309645639704) (lf 3020251149) (lf 3020251149)) (node (lf 14966907023) (lf 8855446071655795523656) (lf 14966907023) (lf 14966907023)) (node (lf 140753663541484) (lf 135251071254566) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004497941) (lf 1080950779504255006) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308920467) (lf 8264898035527627112476) (lf 16308920467) (lf 16308920467)) (node (lf 48934106505241) (lf 882790749182656534) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 1153030367264423972) (lf 3449251) (lf 3449251))) (node (node (lf 119307280507029) (lf 105558753960000) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 810734799982854174) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 140750777180230) (lf 1925349) (lf 1925349)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 6641602578033813061672) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 107761266884616) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 878288798419763216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 6641611572038928285712) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507057873069) (lf 118757188632596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 878296495806578716) (lf 9731956875) (lf 9731956875)) (node (lf 7449468943) (lf 7084333434206809341976) (lf 7449468943) (lf 7449468943)) (node (lf 1089988771729391762) (lf 1107970729612066824) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974935) (lf 127556637229126) (lf 974935) (lf 974935))) (node (node (lf 810733705035423876) (lf 878307491996762156) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 6936804533563976614036) (lf 7896017197248293535772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866572952) (lf 15973179502) (lf 123159866572952) (lf 123159866572952)) (node (lf 3277079) (lf 1044942872669454404) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 999886538786652302) (lf 6198790635077291409424) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516127) (lf 8264952085320225423400) (lf 516127) (lf 516127)) (node (lf 7047274567) (lf 7969876220142187741192) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187435657) (lf 963877532305375248) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046766601) (lf 8265006115321614434320) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745161) (lf 864790090139303988) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584210991) (lf 134150485868566) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 963856087936163868) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461229) (lf 8855301930079440338968) (lf 4362461229) (lf 4362461229)) (node (lf 103366625961301253300994070) (lf 1107970729880502284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862825560) (lf 17181638744) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10268893319) (lf 810743601377476654) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974287270038) (lf 8855401011470265925660) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778327) (lf 91269867634726) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 1071984262045827152) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 7379400270195359711248) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441906360) (lf 7084333445201925619756) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 101164465455116) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 774702703288090648) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 6641530511643681980440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044945627757707400) (lf 8855337980866691924032) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211025) (lf 118758262374436) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731932296) (lf 900809546275553310) (lf 9731932296) (lf 9731932296)) (node (lf 7583834153) (lf 7379409283991684235292) (lf 7583834153) (lf 7583834153)) (node (lf 9076770979996205891734) (lf 738675560972320788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720439936224313406) (lf 8560118002699601379364) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945346057) (lf 864790088797028387) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 7895981169550786134046) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098192) (lf 972885282054144068) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 10846892702916925472774) (lf 6420223621556246741008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1630279) (lf 8855301941074556616748) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 118756785979406) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293082253) (lf 963877532842246168) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403915789) (lf 6346436649659320827928) (lf 59926403915789) (lf 59926403915789)) (node (lf 14899789966) (lf 8855446079352376918102) (lf 14899789966) (lf 14899789966)) (node (lf 16443662547) (lf 118759604551736) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509573) (lf 783718705078321192) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339638464533) (lf 7084324429206577840156) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332377) (lf 1044920335768289302) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 1153040262869221412) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 963877535526600768) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 7379562407478526738462) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 134150821412944) (lf 1925351) (lf 1925351)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 10478164998020038606860) (lf 131948912214083) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 7895981175048344272936) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432583) (lf 774698305241579536) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046766631) (lf 7895990169053459496976) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745223) (lf 8855301942174068244526) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177957) (lf 17181081620) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938927759) (lf 810737553593761820) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 8264925054926368129048) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 14496235600) (lf 16577781975) (lf 16577781975))) (node (node (lf 17044108140551) (lf 94568939421740) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857884217955877012) (lf 864776895999770652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765570287955020955674) (lf 747687708499165220) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3424537) (lf 8781623064364780814404) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 7084234350616960499728) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 8265006128515753967656) (lf 1564847) (lf 1564847)) (node (lf 7986798663) (lf 1153030365385375752) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379382255801213173892) (lf 1008913528579162128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 8265042144118633463824) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 900818887158333492) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 6789140491931134230550) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898505) (lf 1008913529384468508) (lf 44531361898505) (lf 44531361898505)) (node (lf 3154452497) (lf 8855337958876459368472) (lf 3154452497) (lf 3154452497)) (node (lf 122610110881991) (lf 738675560569667598) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248985325) (lf 135255768875116) (lf 17248985325) (lf 17248985325))) (node (node (lf 118208171532435) (lf 864786790463569966) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 6641584558137745408030) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 1098969578946330662) (lf 1843423) (lf 1843423)) (lf 3260709))) (node (node (node (lf 1543577607) (lf 3162479) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 8855139796094808195088) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 8264925065921484406828) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 134149814779916) (lf 7584161833) (lf 7584161833))) (node (node (lf 24740957888517) (lf 878297595049787416) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745468587) (lf 7895909108658213191704) (lf 11745468587) (lf 11745468587)) (node (lf 1486246156182241290) (lf 8265105220901695832128) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7584161873) (lf 134151425392676) (lf 7584161873) (lf 7584161873))) (node (node (lf 10134659219) (lf 86867056287774) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8855148809891132719132) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 891797948303196180) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303352131776) (lf 8707745998485074772004) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48932092846101) (lf 963869282075697204) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703145) (lf 7084333437505344225310) (lf 106115288703145) (lf 106115288703145)) (node (lf 140752589668568) (lf 1107993270875504708) (lf 140752589668568) (lf 140752589668568)) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 756683907872915472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 8855337969871575646252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 135249460641806) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 1008913529116033048) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 7895963151853741735960) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 698140414741495816) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 134152767569976) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 92369916166184) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337380) (lf 8264916049926136627228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288969) (lf 11007123492) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 8560262118987189125158) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 1080969474624847936) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 8855301933377975222302) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891)) (lf 3293509)))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 103364630364308) (lf 1080981565829988419) (lf 103364630364308) (lf 103364630364308)) (node (lf 1548461) (lf 7379481348182792060968) (lf 1548461) (lf 1548461)) (node (lf 15906676933) (lf 7969732104954111623176) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 864780748316999696) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825541157) (lf 7379508356586416799760) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874309) (lf 8855337970971087274030) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 8560036929110215540756) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671480971) (lf 900809546141335580) (lf 10671480971) (lf 10671480971)) (node (lf 131404458745999) (lf 810731501447970840) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974708232082422267924) (lf 828747552983023628) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913337) (lf 16375513168) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256524826167014998022) (lf 963877534184423468) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 900805693018800156) (lf 12819308711) (lf 12819308711)) (node (lf 14899888282) (lf 972867689868099620) (lf 14899888282) (lf 14899888282)) (node (lf 3391773) (lf 972886377069412422) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 8264825971336519286800) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 8265042157312772997160) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 8560262102494514708488) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793767399556) (lf 1080971122617221136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 1080943082922999824) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 1008905279020630068) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194287) (lf 8560027923010472411158) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 774708756708950046) (lf 5435957261) (lf 5435957261)) (node (lf 7583686673) (lf 8265105198911463276568) (lf 7583686673) (lf 7583686673)) (node (lf 135804116164807) (lf 85221681266702) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753864851644) (lf 135256305746036) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14429708439) (lf 95663149309998) (lf 14429708439) (lf 14429708439)) (node (lf 31339638497305) (lf 7895963155152276619294) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826975) (lf 891813891691561016) (lf 1826975) (lf 1826975)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 6641539514444890226704) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 810742496564248620) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 1153040261258608652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95117487743115) (lf 864780748853870616) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772016811) (lf 6420178589958019465240) (lf 15772016811) (lf 15772016811)) (node (lf 15839297676) (lf 1008916274136907848) (lf 15839297676) (lf 15839297676)) (node (lf 141303419363561) (lf 11140726822) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 963877533244899358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 7084306414808068325404) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 1071941933398343700) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 8560181053094384680996) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560988168) (lf 1080962877555081268) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864792845361676440) (lf 8264925058224903012382) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 876645) (lf 1044943975603830854) (lf 876645) (lf 876645)) (lf 3506491))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503532199) (lf 6420241635954756255760) (lf 15503532199) (lf 15503532199)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 7305649321597894688782) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204107) (lf 734173611149213724) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062944631225090188) (lf 6641602569237720039448) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256791027728) (lf 828747552714588168) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7852564533) (lf 13153992772) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339658901) (lf 1008913530189774888) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573461) (lf 7379481341585722294300) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 13154607172) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244301) (lf 8560181064089500958776) (lf 3244301) (lf 3244301))) (node (node (lf 972878684850667656) (lf 109964249694280) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 855787295240175770) (lf 8855337962174994251806) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990819) (lf 140753461534830) (lf 1990819) (lf 1990819)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p38673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ce31d806720e5449621883ab07da1112888c643057a131c88851238076144c0a9846503421fc43c5c8710f150e0e1c183dea1f343e404851218cee1a2a88fc38b0311435e320845b097a435a88ec5f30bea009a88dc45321be43fc878d0f11005443e30c910e8a7f14fc2cf503f88b618fc25e903ea23319dc36486330d69445e3198474a22b177483e51138c8212e4888c6190ce102561c587068127024c0008094a21f12e433550fd88b243f2886c63b20f915162a2859ea217046c0a651098f3e1ea2883c2df07fd4216274814c8fe742143f9510584360632881c03121d5440611c863904e943f602790fca1ff08e431d8274a1fb130c23650958472073484a8092a1f70c2c13950f98ef243de3f18805214143d680e87fca0e741cc3e250f38716062a878c8350f851d6e3ad87f08a7317dc36245358a7214d42cf50efa0d62122876c30d04e543ae228860f0a221192839c7e3100a11d22a8c45b097641ca2a7c54f0b321542874c6ed0c461802873c51308c943862288065091a14ac86f90e1034143962c784790b11438e31190749fbf11647ef4e5d805e00ac72e50e18f1e200286fc6370a5611da86ec0910eef20d43bb50db83d601ac05d43b38c9601bc24243b187620fcc1d950d98c2e19c2829c23720a5434e11c90d28f0b21943c250d78a7a121286ac239053209cc8498090a1a718c403182748f1f216c3c74399858a132405e439587320fb41ca50d18b7611e42a450cf8b6e1762866d0cd219e3b441528ef0a19f0aa41588ec6a19b385c70682a71c11432e11f804904c543261e483c51635431e00e80e51fc94316313826aa18719fc36250c1818e03ea08fc11f004d42fe35484eca17b10dc1d550bb8bfe009a85cc157038542de2f290b58bce1b12427c56d15a90bbe3f1884e84a308dc01a82ef04a142ce0ab818aa163031c09550af8b76167a7fbc2091fee167a856c433205142ae44187e187d21fbc3f04233887608ca854c7190752152a110c2070441429e2dc85d4a14b090c16c8026a0fb016c83e47fb886611123adc75b0ff611d2851c0190c01428631d847588a611d284fc45300ce11da84ec35d07fd426e1f883fd05f542660278186a12f09043248600a12b09d4849cfdb0ee142460ae85350a1d423e263866aa11b16dc277508b857219240368288a11301a48284e05827e05047025087811e1ece3d9908590e61dca3e6c8650f99420e32e827321033f6c424507fa0d6203a83ec45308ea41ee04790798ff621c43b8487790ee21e440a507785ae0c8240cc86d103141d622c84c520e7011423650718c021bcc2cf506f8c7a19b2836c8390b9121ae203843e8ecf1d9c435446388a2118a238c45308e141ae43887faa0d341a4771828d1da141a615182971d89419e00180daa0cb08dc128506380d602da830c06900de13ba82fc4fd0db1417631e866aa0b7364c6c487211b1541662288607093e118a82bc77f0f6941562db85d48ddf1bbc2cf505386de182401c8252a0a30b5c065812aa09f413c09f81311cd9413e72181391ca141360ab81869fc310e47f0504b8e1e1d1a3afc83f10821faa118c2090461113e29890190f55063e3a087430dda187430041898312003c0c7444d847e010c3128389057e09a205fc44f07d6113205ec0bf001602f23aec0090ebe1d72824c5cb208f1d34822cfc9106d410e41d879790da1e5a820c60904a140fe29d8484a07b032c189812aa0770d941ff503986ba0eb281bc04f031540d622c823f00a2009a42bc87110ad40ce2a0859e9a8b35142cf47f7906a1fda815c8730f651eee0ac83fe8ecb1d943dd40cd841a033212cc259004d1db63d785cb0eda210a3d3d02b0f4d40c63548326a05f0c4c1ff502d82520c9a815c879106d40a616b8326a04f13a4785502587ba402a119c5bf041204a411950238fea1dfe432877ea04310542255017840e405a3c4c85b0f11214e4328852a03f1a6c3538c828fb31db43ec501d90e61fca40fc879103d406e3cf8838904f210441350198ece208a806c2072019405e2098220a02b1fdc41a87b8a0271f5443687a0a0231fcc439884aa01f0d4c19e8a92a01b10841104f3185ae0c8a352c2d70d4a096c17e46758cea1c9c3948eee8ceb3bc43958f248ce719cc2f2867490c33bdc795872d1e611da63b48860a0171044222500987ba1112803c3d91f8140161da83f90655400e07a8220a003090c12283fe9fff0b5c1804a85950a2ae41a38c769ffb107c35387449ff71f9c3cfc8750f3d3fe612b841705f53fde0ae82308fa721d43e94ff588ba167a7f9c55b0a0e14727f8c5070a613fbe07b825f06053fb61ae8feb85ae105c1ff4a8586920d4c5424fe98a0a167a7f3c41902fe087a3b7c76f103e14c27f2c221043a10640c54fe387aa07fa7f0c209035608c27efc62308d93f763d88fdb90e21ef23f6c76d0fd921163ad88450bc53f661ea809d1faf06bc0ff4fd582ae009a7e9c20904653f4612e82cc9f9f1f947e6c8790f4d3f2e44087ad90821eb27e4c87910ed3f1e06783009f8b11141f683ac9f870f5c7e0c40f08893efe20b82fc9f7b21dc43c87e49f77081c07c87a3883a08823b5c76b0f453ee62fb85e70842087c3a2817f0e0d087e103821e9f6f080c2d1840704293ed610285ad084e089a2e7c0b3040117362e785910b99) (ReplayFast.packedGroup 6 0x7ac0e1843923023f4a854c7590fe119be3378fe580d60dcc00790a89e8b3d7c14b8f448cdf3b341b9800f008a00fc3378f5583d6028c7aa8e650266392a7aacab520aa2adc55985571d9d19be0358f550cde151c82590a903d207ac7a68fe51ed14206808919a9ec342048cd466f8cde3d7c24f8f509eab12a424e8f549cf73d7c73f8f4521aa18c48ce8fdb109219748cd86031ea213647b0437386e601ac8c9806b22e641041b98ecd05160af41628f431cf63d2c02f912b09223d340f584ef0b6e16328cec05f061618c4139519b8c0e19728c7c647090945ce8b9918ea33312142f2912ca31f0dcc035918f2332464a83fc62f0dae11d483f8502a3333b34841828b1d8e0ae48cb5193817607a4763518f8a8e455e7688ecf0e423b62878d0f121fd453e173836d0f8d19be24984891ea90dce0358ecd229e02ec86d81e3231e410427891570c7a0dcc33786df1db50dce7448ecf076e186430b8ec9072a3b5c2898373196d453e035828b229e464c15e9041232d46368c68e8122563d1a8cbce651d963b148cac061225543ee87d90a0a327453c0358ecd231e07ac05b812d2326439e7328ed11d96018431786d721cd464e2a391919da21c8c76c518f9d9e1cb4768514fa29e45ce0f5858aa2cf1664277514f876e01ac766914f2082455e76784911d95453e164904b2105451e06e8026a257428431d830b21f5448e2dc8fd29d0b44b43118e84a107420c7ae84931ed1446e22c80e1004d4406850863b06160a4c87dc8050f8a09ca7a4c2ad05263d22879c649051143a68748f5d09123d4a874c49d09223d427f2cf4705363f92873c4750ffe203486fc5030b82163286ac6d71ebd3f967408f691e8e3db402f8fe5220142a60e18439212b16fc7e94fe58c62017c3e188031fca3d742498474a10712a42488f5ea097193c24250418c8212127f2c5470e463db243cc1cb224505767fa815c90eb1934854487380b24352438c299212921b61038fe490cb18c484148638c06453a430c20922e5216e3229166908f019c89546758cea2182420c1f321e520fe02a9156906b1b248a3483380b243ea418c45921d120be033911a905b114c86f482b846e410240dc5af20950856101821484530814114424f846e093a12ac23704a9093611b824c84a708dc12942178406085a10cc2030431084610182108427080c109446188a21182115c2050455089e102822684ef08e413b426f847209ba23bc45308ed09ce11c827284e308e413847ef8946439a3d7c7ef0f5d1e963f787a48f371fbc3cd47dd90821f72409c841107d1f8e420881a8f3321043cc47798fc61de23e7c8350f9d200e41a88028f2320d43c84787906a1e1a404c86310111f5643687d48fa321d43e847c790ea1f1a3efc8790fbd1d8e42d876289af219426b42d590ca0b52406c86510250d6e439835a8efb21cc3be475990e21d622f1c8470bc5165e4198596901720bc2cb47df9056165a3eec8310b2d1f46416859689af202c26b47cf901a135a1f4c7df07d11f1e3ee83e886b71f3c1ad47638fa20d6a16ac7c705a900263b180088ec31d8400447598eb2002288bc061222d0e660fa8398a1ff019c87f43b388b60eca862c23f2189422e120908a84a31834128509188ba4242850c0672141414e1539052a01710cc805503d80e640f23d1c2070f45057e105815e85c7090c171428984820a2210ec2070439088e103822284d708fc1354269847e09a2132c23f04c9099e11f8266890b116c242450f88ba143a131c23f04c508be104822e846b082411a422d841208b22a3c64b0a8d463603080671cf1462e1fc83f50759177e0858026860b177c35a42ff85fe0fbc18251898c4615428c3c6bf0dc946160b081faa1cf00ec8735083852e420a8c1c4bf08b614ec1d951818b7216327f6c4371fd90c6e120908b062a0c6c8bd438388860e0a8bfc36903151f163f187c4a29f0ab48a7517d81e213828bdc39b07fd45e62dd84eea2ef191438c508384720c343669082a2eb420432e50e182a64382824c5ab209145ce21c822ca2e343bc32e516f8f1621228b6c5bf09d945ae28c91699072205e43a8816a1cf114430390e6a2b3114c8ac415d8dde167c0ae850ea2cf14e438c446588a2119213ac23904e9459620d83fea2c704bc04751618c5e11d28afc5df0cb9457601681d50121456e0908026a2b3149c23b50ed847243b2411c52d0b2e208c436882ea2af18c487d51558c0e18ac366865ca2a704ec04747bd90e21ef486940958dda188c04a42ef8ef20bbc32e515185de1de28a7c6d30cb945360a981cb0341450e0f791428a87424c045453f8a8614fa86bc07921ad452e273859e8a8f116c03c85470909001e0038108a29310c41d7485190e621423c0c8710f0121664328858a28f0bb4305912090bf18ec0338239061a217a8a2c1f12287010405d485f8cee09cc35a87c50fc6217a87ec61921f911b622c804b08d945060608108a27f046c05e47db90f21f6c1f4513d838a162a887c641221d43ee11c829521f544ee07c8186a2731bb438c512b8a4e44aa89bc5dd08e944d63bc87e3100a11ce2298472a257114c895513388360e3a895c2990c7644ac87f50f780ce43dc87f513183c602ea87bd0f70f8944be2898ab2a25b1164236512ba1e211da894c1090f0a1ffa893c63f0cd9)) (q (ReplayFast.packedGroup 6 0x13ca7b6d02b04a53d9e03784c101711ede2df82308f131e243db4f65808a131c05c4f63876e0ec27b0c419043d3d7e01e86091ebb19744258f5ba03a118a7acc03d22fe094a64dc63119353d5e318829d04e53d4e2e087569e9b18ec033830d21f5118601d84609e97193c08d82889dab1a7c37245df82ae177c85c4ecb863a43ca75fd0811cc53aa621c83ae833f054c0e4819e9d3301948ac4bfb87a61112083c1071cc9200621884468ebb00dc33747238b921f4441c466f8a022044407901d20d619ba38ec061222e0c3c894463786ba0e3a2ccc2df0c010e1619383f905ba009c0af83838b3213ca083c75d00da041c2438ecd070a11bc030872305720e8c6bb8ed90c6e11d43ff880110b21e3c5fd84c90c860e84767828923463aa438e8307229a3b5c76d8e890c2e07bc1c1866d06361b8476a91191da52fee03084871da23d3476781f502723afc83f4723870a11bc3ae81071d8e1c8c2648ecf0e561c945fd47239d8e3b4439187291db23d4c76b4e858b3613ba38dd0f5222d110e23784f0870b1d740838ecb1d323d5c22f86511d0a36742658f4b03ea0ae41d18f650e363d8c7b384f106360e1422183de9e973d2c39187291eca3d8c7a9c64d22713d4606482e29d973d447a98eca9eaf3d5c7af84c91eb93d5e25f84c11ed13a1674281069e9b3d347684f53820e13047684f518eba19447a6d1930e420e8c76c4ec1886a112a740c57b0ac22d023aece651d8a3a0408384870eb93af630580c3006e0bb406d902308c53a0676281071d82041c7408ebc9d0b12fc7674e819d9a041c2438e8520d23b4431887271d013d1631e86150db619b2764c5610ada2aea760c4c11d953afe2e085889d7b3b3c25f8eca9d7746a42804e999d7612fc74c4ebb9eba12ec7a94bfb97f613c2742c10709763d7c39087271d0a3d92230c51308c13ae63cf8fb697f73b645fd8ed69d6f10cc2244eb58de645da74cc4c51ea13a167b18bfb09e13a0636b919d1fb621248cd865d1eb23d6c30187371ead39f62bd85611479326e8ce86d71ec12cce23a86cb22e11d6e4248373a0d64282083ce65020e01b464d8373057a1d6a1b9c10700da326c1b9875b817a02ec01f814a86e73b341b98c9b1d72041c3ad806d20960ae47658ecd02722ccc8738ec703a23b3a599c1391666149c8738ece9cc700dc82c4bfb8dda45da3adc06d20962fec05d8045007e1d6a5fdcebf00da412c75d862f00c211d43ff880d0572398c09c86d721bd041e7328ec5020e3ae43aed0a1100a1f1431d80610eb9253630784648ebb0c2c13b4107820e44dc76541959fb609d2083ce6506e63ae4083912b19361d7483481948ebb041c75c828b232d041e75c8c9b06e63b34037918f1cfa02f405d812d0052011401f8041020d06564308bba820f2184754805d0eba25345fd8951032a041c0618e4a929b01747688ec5032606647258ec904722804061894c8ebb01744728ec51c963b543ae80c306221e0c0844bbb95ea30f40cc8bba9cfb3b341b98eb900de463c242862905163a0473e8ec500ba3b4476a8ec90c0e219273ece7d22ad3a0e18582729d033afc75a8ec100be0c4436582730f823f6c42c884922be1ad2724ce49021139fe35f84f09cfb01bc24285e520e939ee31f86709937399464d81f523223ae4854803f1cfa39fc05680971cf63b1c7628293232d39fe0fa919f1d963b1c762829321ed39f676580611d9a3b4431781390dae11d43ff8e79901a1402730c413043d326e7328e6123223ae41b98c9b015a025c73c8e7b8c860a247a484f09cf30dcc75c9191193602b47308e7903de3b2c7548ecf0a4e13c431e8cdd21b23a2428a8ed69cf33b2c73c8f4d1e8e0a4c8c64e799d9639e42938c3d1d8a0a4c7634e7980c23adc8808eb49cc339847324e639d7a3adc3968ebe9cc339841b98eb9232201b464d80ad2152398c1d181ef048200fc0e284f122ce422c35f839b07a63aa40af911b1d96469c74c8f691eda43847a94e639d8e3aa47658ecf0a4e30f41568ed09cc3464475c90a9007e0dcc8d081ef1cf6398c7308e831cf23a0473f863100ce149c23b87fd203a1fbc7428e7c9cf7464475c90a906e63b3464d80ad1e8a39ea895d12b1d693d16762912b1e8a3da414b918c9e8b149c8348c3c9cf73d1473d512b80be3aec75f82972255326e76684f120aa21848d291ad0202468c64d8ce30d7e13f467251a1a3223ae48d051ada3462fea8c8c06f076641048d681f523223b1a8d6c06f2082455e1d991569e931afc3394eb99d9a3d2475c51ab8dbe19aa8cfc2bd00da02e2841c63f22713d267a4918109de16dc2c34f49a30242a401f8ecd200a420a7a1cf491e9e0a5c7a150a9a33e13724a6d0a920b1041e083894d1c913ae675c8ecb09123b2275cc06f20823b2424f8ed09c931e143b0475b9c923afc75d8eb90c5e018401b875b20b146a640687f49d0b1c9c74251a78a4e30f4665834f19c91d7602f82391d12392c75481530066030c3ae51a5956a468e7658ecf0a4e3aa28d0cec51d8e468414d8ed0a34343dc765519f808a44b48ccc61f09c1464e768872d1d8d4606022806f233145ce2b08f6ca26f01bc82050d5808a401630c912c9fcb36742cf4f55886e4012337d13708c50dce7f2866f06e600fc7aa8ecc8cdf01ac337904106e601140078ecd21d2) (q (ReplayFast.packedGroup 6 0x4544047533b8b5a4bba99cc30f02620d5299bc64305114cd62568dcc9a8b3514187830b1b6935162cd859d1a720c346a253339b560c2c69d533188b613ba996c20b041a4cb2997d093011d4cb6133823f0bd6009a995c427087d4ca699284c7264f4c9c14682a119f94c9e6cb829519f54c9699282a3052e365a992cda1051a36ca991d01d12994c86317907ca63f0a8c8a6882aa63b082c1068987130a009a8fcc64f00f647e2132c38904c94c6e13c83d5059d4c662b68abea62f090c1208320a62b168c92141bda01a011c95f41b7836e06f401353138b56080c2d187d0a6230e3496b530f85ba0c9a986c45909b51a3634a868d0c014c2e38187050c014c2621c85bd037e08c2983c5f10bca1c1a982c439035608b2981c5bd035a08ba980c5bd035a08c297fc439037608b297ec5a325cd4bee97984daa5f3168c97392f7a036172297ac5a325ce406c2e547a78f4e1732979c62323a644b4978c0f504454bbe11492ed8f4e1722975cfc91f9a10bc95982290d5203f427a52e98b7613d2973c40d01aa085a972c27906494b8e08a8328a5c3033c07e814aa5bf09e41ef52dd8a6e13ba96dc4210e814b66283855d0a394b5e312826aa5ab0f5413e82c6a5a71bec28e43298b76120c27a432586520fd419252ab88324aaa968c69b09b54b3e13c83b0a59b1bbc28752cb84f24b268c58322a58f06c40ff52598e9648ec1de9258a58b1c3c94552c390fa1d2a960c0f120194afe210821ea57b03c410e415f8a16057a804c43320114aee24184eea57310543aa9224a56f10543a152b58d5e4ace21785b30e994ac638086570e694abe21883fe8fb31f6439a52ad881209241e0837aa55705fc11152a98866401a953c7550e8514e62f88538a54b1bcc28752a38ada2cc2950c755219d4a7e398923b0e9540c607e9030a53b1884132529b84f20c8a94cc41308914a5e3a980be8b8b16842b685c4a52b18943108744a52703c480b52918ada1472947c4210e854a361f18378a517141c2ad8530a51316d42ec52878ea2433a942c5950a391f663ec886ea5070a0c85e468f8d321a3c30052638b5e498a940c70f24ff10a43a54bfb88622fea93ec11b064149ee4138530a4f30f44222525184ae0d7c1c748778a0e156c387851d10ee1d2a075c41f24a1037e07580dea4ef095c1c752758c8619aa939c6af0e99037e06f8026a4e3043c066526f86ba0e4a936c61f225949ae384819107611e8e3d1821f008e038c0bb8026a4d31afc19152678f4a2072932c7ed10dd49463a89250a4c71c3c3a552618c4209a292fc25724b6497639b82fca4b7095c1c85237882248da077c0ef2019496638087308baf16d42c085d6a4af160482a525580e6009a929c09d05a1494634e8742a49f16e47f0524d882a48da925c5610b994926217874b248f3f2c11452458dde1c1a921c167042949061fc82fca47f033c10c523d8e6248ee3b3887ca4731f7444052378866112a91ac5070a5948ce0b88218904f209c44052318c4a0992917c4311f830f2c7e0522d809a098a915c1910e120eba914c2790641489e30d8264a44b10c41e98448a447016424c863b012241e423b52218c26469a90fc1e3217148760218266a43744dc26081b3017544de2609136a433015409a808aa42f074c8d287b301253f560388fd4a42b050404952138c7609ca8b2c70706ba4592908d1a70276421a907c5dd04e548363bb8092a41709ac07c8188a41300bc09d908723e1481e09d8092a40b18c402c8274a40718c430486d70cb9253628b894c9d9701cc7655105808e44140c69001228d440601684a5220148060248266a3ff0dbc12651fd854218441ba808b0f66094a8e4c04d23913d663098f58a3f716f47e95105808e44128fcc62700a2437a8fbcfed051147d60268625071a09a28f9c4b7225947c630491a6a3df10c480351ed8c5e126c017860905dd47ae17183fea3d31a0c17151e782b6143a8f2c5f70bce1c1a8f1c6090c561b348a691a6a2c700ac02a9162a3c314f425b904aa3bf00ac315813d0d960bbe177808ea3bb189c028912c8a6f14dc299859e82eb05d412951db83b2024a8ecc627071a03cc1354b338c562cca8ebc6132201475602890e0a3a7013c7ef51d1806241f28e7c611234d473625c912ca1c30adc87050ed8c6a43b28e5c2e901b54726160861b238f0e1c13451c386e2470a8e2c6170cd5470e3088252a383184c23151bf8c6600ac09e907c8f130d741d741758f1205d28dec04b200946ee30c91b9898619c28dbc08f212609ca8dac641236712f433851b18c8619c28d7c07721c146b63278288870341e404642f387020bca8d5c6d709261972831c1eb20c546a63c587b0a34f00d41749064a34b00ec8d1c36f04a5436e26480430586436a405c8191015468631282689edb3db4425519786ba10dc1d75193882e3ffa8c8c61b098246363208670a2ff069c0af517180d607a405d515f8586010c03690e0a2b3186c133515788663f0a8a6d02b10961972895c6190aa1446e01e861322020dbc88cc7f90eca094a880c51308c943d61b987b0a1cf0a8c25190e68a8b15042a242f385e6098a879c63d2355439e3099065202a1192870c6430c36437e14482691fda099a0c9c1930eb12ad655a8a390332298a854c32f146142063138266a0ff010c13150238b76) (ReplayFast.packedGroup 6 0xbec67d82e918a135c6105820d1ae10656105820d032a35c69a99326832b13746b881951a3a01649a2820b041a40d49bc8e5d1a5637d6047909321d935c60ca8d1d1a4a4d14679820b041a12842558d211a4e40d49bc90fd21ae39746958d151a2e071c2a14195a68a33cc32084e1041608340159373090e137481a81951b5e365c2558db121fa435c6a88d6500ae071c8fe8db70d3647120cad34526e633cc26e9379005601647008ded095637d46b8903f011637f43b8863903294de66798d3109c135c66fa90fd21ae357c0e38d709c030ff4106859b07ee082435483231c0213ca9bbcdaf094236aa2a1c0590a8643b29b9d37309b94dd680a91c0a6e74d14679864109c20ff410583f1041a40d425c82fb1a624dcc02c9374a6e7083410590350c2a4dcc9bacdaf1b6a365c36782e918ee1b846dd53738056023c3ba880d0ee23f6c876866b0d8e14046f64d318db6443a679c19307fa082c1f8820d1a5234246f58db302760a549b98df719e6374481a82fb1b420b2c1748d3114d933ce9b98df700b20a5409d802b0942023c3b98771203a3f6c23185dd106633ca9b9c059052a04ec015820b041a1b3c18690ed0f821f0c3e6877706aa023c17484a11b4240d46e85371828a29ba99ec20b040e01341c381f3030937161558dc4a67334746da8dad0e3a34e299ac02b00623482881c643220547c68f8931115060ccc5585311865e0cf454651f194fe2a6c1a48a90a3db18cc83e511f85420aac6cc5103857619b282bd05701b53f767ee90ec9cbb00bc0158d1a9bf70a849104cf389d2350a44bc04d2621079645785571155064e6fd81e50416083483d9035032633c467d8d0505d200d415191f109261ed4681877f09d24d3c679419387e20ff4106820b03ca41ec81a82fb1bf6121c10484af055e12b424d93451bd2349472e8ecd1bb608dc17491f109d2463c3d887b9029234fc29e8777112e296c06180551ad6064c90c4dfb83ca082c1068dfb206a41ee83d84a7266941ee682849f1a0137ee0f2820d041237ec6788d0b19f6341436682e9054647c409f87b50f9a4ce41aa8cf3060e38060a7812a9bf7082c10684af055e129c256849b268a37346f48d251cba37b47668ddb08b21b3417491f10f6a1ee43e6877706aa0c346d7824123c2009c6b5804f26a2356223bd07b08ed079667c82af03ca13849a28e011a4e349436b8dfb2206346c017911f1cf21dd2700c20d04164d4c70051e3a6ca359a700ccf9268a079470091e31aee47b499e536f863a365a8f1c2af0ca2166c2ce8fe52412478c02c805500ae37846d68d3d1ad24dae76583a105a14d9e105820d26a740d426e533d855e48248f180551bea13a46a0531981a61d628f6c2af23e248248f187b900aa015c3bb9207038a4d946b884e91a65447e9b9808f038a015c88f5103855e37ec22d820b041a08fc3109035004e3484014804d1a2a440c9b99351038a447e9b28d16a2071dcc3bb901d109a25348aa919b1a5a34ac31686310cfe34bc68e86ed212d37ee105820d1a4637ec317805b206a348401890eba67a466a700c02b26a537ee68d8d231bb3016c8f64dc9811e016c6c14d758b3613b26b9c06710c91c7606181310e3934c627481488e430a8c8f841e589c2079439087270ca521d60159207011e07640e780591b32358c1d08d968e430abc270820b041a1cb439387210fde40d469888751a5a37246d2920900b20e8c6db4d31855e34bc6d3920923c6016c02a8dfd1bca13a46a34875841a082c81a8459055e1cdc6988da92412478c02c936e8fdf375439b8dd883cb13843938653055e0792329cd0d0e6e34420f2c4e10e421c9c3968555006235d40f287f1203a3f6c835884b22aa194c8cd86d70fde35cc43a805b08ee15a4048487590ea378a3f7c05904e60cfc047465389c21cb46ba81e5203a212c8aa87f5101a1c84393845f0ca218bc32987ee90eb166c2ce8de51b5a1bb443a47ef89c237ec9b587ef1ae613a40a081492632140a3f7c5550dba135470085470fdd35d601887210e4e181c3b98777203a213423291550ab635d4317863126d6116c88193711cc634b26bac777109a45546fd877120d6466c23b86c70dae35d49b54dfb9bfe1cdc6fd4d758c8e19fc22d8777109a45543b88fdb0ee64074881805904e60c1c362447780b611da6b9cd251bda458c2748d3e8fdf35d49b38d3083cb0abc01887ef21d635ec0f2813b240e023c0e28d7300b2081c6db911f1aa135ce6b981e5840e3454696838b031207140f2809100ae345a6b9c207240e07140e79375074206241c58d72a6eb0e846a553738126481c0a08d24a207440c6f79371a6de1cdc700536f8c3a1bb439b8dff1b764db633f9096a6d7379c39b8de2a6d3082c1038186a6cf073c9034381870220b29b2c20b041214f40e1425f84be0bea85dc20b041a17f485d5363890e44b29afc05b054a4d7a9b0c29926bf0764048511d8416083488e535d8b364d6e31e864109d94d6630a93578db619aa9aac619098646c29a9c2af26414d4602b81c701154d3e061813101b53aee75d8462a69b12b42748ddea697118c3f9808e90ab21543fb8462a69340ac3e55347a68e01440228cfaa68f34040218d9aa68b050409d8d24a687359c1d08dbca0cf419c045534183a6071c6cc83a11ac54cfe0278d4ea67b)))) (q (q (ReplayFast.packedGroup 6 0x447486186dd1a91343e6a1830b1b6534366cb830b1a6d341e2cd86db09ba443c27747879b0a33d409f83f707fa0c840ca83f126ce0bec27082070b36341c4c2891105d2034c6ce8d971a6e017c26e84f302121e1c3e18d311b2e4c948ce8da09a0f036c682cd0309b9029653f80a51819340e105820d08b201140134cf5832a036c105820d1a46116c67a8027008a137267acd8507ee0ff41908d1d1a2604e4185814b11350656337846f07e20ff49b382fb1b0a036c2708cf51aea33dc0ca84dc99ff12246e84195a64a04fc105820d008a009c67f8d031aee0ba40ca80b11129340e4c88d0185d235da67fc48724d933de27080db0c2a4d7436d908f09b933d6237859b1a3a346c26e8cf51a52131c41684ec99eb0a342498cf18eb6480a337c45909b9194e1fe83f7041a082409584e906450656105820d12d625b4013419388de35d206dc6531a0a06546ed805b0cde4d1469281931c02166c27684ef19e220446d78ecb01b60a2c6fd8ecc99e306540c98e0109c2121c4164811852a4432337c20b041a397481a93348ca713840c981951c02082c2cd820d0cde33c4681865319f640d46808037091235d42778d110e6e343430784630fe241ac8508cfd01b70adc7654003891200dc280875d1022000c3be80da8ca719bc678813f032a340c0c98e0107fa0fc42cd859d048e0ba417d865305160a7c9938cff0c860a241d083a319ee154c687852b1512046c0a4465387e20ff412382fb0cde33c417484e10326065470086150416081c106865319ea35d436d84dd268e1164027802712d6061c0c6899787b60b1a329c1950b3613b41f883fd048e0bec67882e909c2064c0ca8e010c2a082c10686db0c7a137422c866b098611a46838027132e1454329482d8c2a3482337c4e10326065470086150cde121c24a882d1bc2348636d905c905b166c85f466fa68a13840c981951c021854105820d105a348c02d8da705160a541508d1d1a3640d492493351a421b1c3374da780b6082c1068da71a3640d499a8d21011e1dcc80e911508c5369e02d84e10c2a00bc04787730ee21dd480e906b101a470469093531a561b6c9a390a11a3920b626e8dbf105a11641f883fd048e0bec9a2820b041a369c013814f1129369e1f883fd048e0bec150802b268a0654103804f08d22dc46388da71aae05a40b880930f6609326d3c2a10056016c6fd482d9b7e00ac9a28193032a380427083fd04160fc42cd859d041a4d9c17d8fe500b64dcc1559327223e20b412083a1074620146b185531b4e1de4295808d133e4d04013933f09b94dce02d802b268a18548df808f1b461dc436d906b26e54de6145859b26eb3d1427652498c8619b26dfc19505d236fc3b8906b24924d9c41653538d9e1402416c59b0b3a3f946cc805b26a60e841d18d63105a369a924cdbf0ee241ac17484e1032606547008615055649248df93671b461b6c9b9c4dd268e4d4e8508d96a68f116431e820b041a090401384690cd54926174820b041a4d4c6ce4dbf85d20b949a28193032a3804924805b00b2015c6d68d9d1ad20adc99683a1009a36fc6ab82ab03a6024a924c2e900564d140c981951c02023c0468295055649246d68d9d1b7e0e848e48d69038e355a924c34505560a5417493450326065470084e104160834280880f20d611d431984dd206a365c6d18d5b1b3138066948d091bd6377c9a2820b041a38049a98da09c03016c24a802b054237ee88a9210832b064c0ca8d8a9ae312849ba8dfa832b13849b981949ab70aec7a24195832a137243ac8751b9e12846f44875894a12ac6e647cb8e120c162d99248832b138430a820d0416116c0ca8241004e0ff41f883fb206a12e402782fb20960c149a287cb1ae2380488f838f26f2151c0fe93471ab60ba47668d9f10ea368c3ba86cf1cf14de61f883fb071e412c2cd859d0a9a06cc9a38d5b05d2367c6cc87251b4d356e1038b7118ba2c0c0b38d539ab607646a9534787e20fec1c78d1b1a2a347c0e9836f163946e608d8a749c03166c2ce82bb074237be73d854c9ae3193c42b82bb23711f2e270819507e20ff4106820b206a0bec18293450972412c291845b0482009c02780290f96349468d8d1509560a8469390d71a2e015c0a981c726a2342e3b88cf38f1606823e5c59b097213cc825820d0416116c1208027009e40d401483f107f61f2c7668d5905d2342c6f481d519e60e841c78dc106de06cc57f4cf3854235ac9a88773205647fc67991129a170a8432790d71ad6015c0e3935123fa1dcc6f7902b21b247fc679c2bb1b811f2e25c904b041a082c22d8241004e013c81a83f107f612ac3e591ad05760e3c42b8d9f1ab6370c17481d306de2bfc0d981fc90af0fdc1fd903f21ae0eba3e5c11b0972083410590350c2a193c3e582e91b521b8433547cb8c2a09e453682a12372367a182c20d0416116c1208027009e40d422f8cf11a0a342c9a386cf05d2444c67a83f107f60aec67f838f06de31943708d10832b082c1068cf3032a33c46828cfd027e35c470093791a160c3431a86cf26fa40d467d803505d20d543e587c92056215c1829064a6fb34141fb83fb1a021274683937ba07e435c1da5379a6f21372700c4e119e638049b9cd3109b938060ca8cfd19e233cc1fe820b07e20fdc10683231a160c3426e90350972) (q (ReplayFast.packedGroup 6 0x1d94766482f9a1220bc6ed4d139b8a1ef2684c195028234243b98dc89a13407468490591afd342626c8d8c905736340ca800b00960124076882b203a37146e587bd1b36050436b8dd8905720ac3fe91611b0520ae106820900b6016402a8dad1a7a0c7409547658eca20aa417c19526411ef626c8dcc8227136469d4095832a02943de8d0900e6044c68980951a3a36b46da91bf1b5d02560ca80a51a1201cc08987bd1a26349403880531a3618c46949335005600b46918d17105e34ac68a8d7310e2181468f80951a5934a605280531a36065404787711fb63d5c18681950c62346c83e8de09a4b02940298d1b1a5236cc6fb802b1be9044e0528d0900e61ef468d8d2f0226377c6948db300562042089c7bd1a1234bc05280530016346c0ca81130f861ddc0478093005600b40e293691a29044e0ca87bd1a12350c69781131b1a19fc052807100e6006400d8d1b07e23494317907d005620bc3228d63031d34960ca87bd1a12029403880731b5a434c6b44113814a01c40398053060e044c6928ddf1b5a37ac7ab4d25814a014c68d84531a4a34a46d9802b0c7646da692c0a500a6346c03e82071a4a37ac7ab8d1d1aca482436b802b1b2e29f445c8a571572023c16784d30ee21dd499e87cd1aa20d540a993189bd702940298d1b0f861ddc6f7808e9a4b34946d7802b265e3d5a697d11f1bd6126c6ed482f9a52345c68e8d2f093620ba6a1cd431bdf00ac68c4d439a3602943de8d0900e6363436e8de71bde350c4088db29bdf18bc24d8d1b032a41f26e2c60708c535be31d88329ac719fc36e86c49a27344c24d8d43892a37aa689cddf095a376a688cd37222e368a684ce850f7b346c052807d032a36341fe83f700f601d419087bd21360b2c0a48dfb14de3804536833314f933f66d98db522aa36aa3dec07d014a01ec67e82cf00ea01e4029800b1a361ef4243807d032a3634684926d20f534266948d6f1b66343c6f5802b095646b46f98771267a4d446ae47bd80ea01ec02981950f7a34a46a18db31a1e4d1a137cd3f1b5e3424185826e8f7b01d403c807b00a606546888d391a66344c01587bd011d344603d81951a121dc47ed919d1af134268b18d188f7b1ef43b84cfd814a01d403d8d1b00fa065467e8d0f1a1201d423e814914e934262568cff9b5e0c2c69f4cfd87ee029403a83fd00f60c8468d807d26e106566c6828b032a358c82e8cff0526029403d828b032a358c67f8293014a41740398d630b3613d433f819505160fec2ce905d19fa0abc1508da10c420a4c052801b0016425c134838907461be267ec2af1b8906562cd935b032a0a2c14980a50016456430a869f0cd90a4e0248292832b065414593270c8633f43c38d1099fb0654993828b0542190c6d487878c2a1e1a003c007034133ee67e8cfb1a11358e0ca8cf899ff35dc1548d8a99fb33f46d9828f1b4133f614e82a91b2d33ee67e829119f51fde67f8dea8a93078c05a42938c420bdc1334195852635e40368549051602943fb8194852715241498d7a8a930a2c2a481f51ac60e8c82d81f50b3607a42ce83a30a9a44dc9ba4d638a9207a40fa828b0b3616746b1908f0c2a13046f791369ac74de48474d03828602922a4c28b0b36340c2a4806900da01bc0358d65052e4d322a4cd030516082c10480a5007e02ec3fb8d631ac2070c1d285489ac74c941d08d63054635ba3fbc2f70fed4d366b78f4509e933fe67f8dde8a93166c2ce84c109921522681cd0320c3002c01f80a49a074184681532980d23a12681cd0326ba0644145859b0b3a02ec05a80a502864ca499284c10992152c9b4934d051a041a994c20b0b36083412080da9a074d7414590610176340c1209328a0c3166c830535d8516166c310826705ee4184052534d8b3a166c0c8854b1b6236b46d58d510a4e144c0e58b38a6931fcc8ae41758c220dd40ba534784de458a9a2c2c123694cfe14a830b039a4864137d09304dd4cce02380faa663082c106824100f6009a996c613007a421e8439064a63b081c10680fb0096136a911c2b1039a024a910c28f011d46b67ed826ea29b16cc114511f892a4d3288ac603053a1972875d07b21d63732886c13d1a31430e6f690ed1b5d42fe7e7843e9adb01ec8d645678ace06646b6508f9b160a5c6bc505d852a0abc6d94e018dba36526fdc59b09e536fe1858a6e9b4f1c846ced34906a9218e8a888629a9312548df48478932211a690c1cf0a4e488a68dc0a51a3204c409d8d3500d233e2682c03d0c2634149104d079a36341c24684a31bb9346e6e58dd1092e373a683cddf091637ca682d01508c534063908609229933de249849f1b95036e9988026814b036c05282411a0933d622d84ec8fef010c99647878dc219b20cacd77053e35ea052c0db09c20ff41f883f7041a08249b382fb0f0e33d40ca83231aea04ac052828b264a18549ae84c10ce1029609680a51a023462052c0a5263906563c384e101b636149b383f107fa0bec0ca8cf70fed33d63c3819507e20ff49b382fb1b0a036c2708d0719ee33d2683c7f719eb35e41868d8e8fef166c2ce84e91a463f946ef82e90e421b5c3dc87f71cc6372c6f38d030dba269a3c3c3fd26ce361406d84e107ee0c8467a87871a8a341c686803505d2343c39087b50f721dfc3fb8d1b1cc64cca68dd34f008a) (ReplayFast.packedGroup 6 0x1f41fe83f70f7a1e1c9988075064205245498d311a891e1e05280531a36064c04a81951b1a348c416802b011e1dd440687868f7b137405280531a36064c04a81951b1a12e4691802b011e1dd440687870c7a1ef46f34787a6a637820c9c081012a082c1038193005600b43c393351cba345487e91c91a4e347c0c6838d0e5634b23c3cd8d1056064e3c381929a270834104831d00e604aa688c1411a2d1e1e04087871b1a025436d863d1a16363433f846f0b361b1408d84ee9a17081c10686a701f533ce00d90a28f0f11bc6c68095014a33cc33f86db0c7a1e1a679c05b032a346c047877120d63f6c6c680950c2a33cc685864320fa17743198d2b2422344415b866d0dc237fa685c46f267235149094cf380b6346c04787711fb602940398d8f21da35e23c3c59b0f0e1b12417c463202a41923dec59b1ac61e1e09384ee822733cc0e990dd0f7102060408d75012a044c32180811b1a166c3c3831d09dd044e089808100160294024804b005206546d58d971b5a016c247882f1b5d044e02c80810052363404a8195022635d431e8787060e1ef441f8de51bb618e40a091b6907f18ec87d47bd9b1a06540408095022635d431e80110c2a004c33f860100160294023804b00521bb43de81411b091ef602c808f10221dcc6e58d572646378a089c00b014a012c089848f0942376a089cdcb092a3732040c00b014a02540408113207e435c1fd83f704da0ed2089c0590c820124023804b0052004400580131b1a18540ca887502261ef46a78d59105f05043f7c08f0ee640748e047bd809621d402c8029032a1ef43b98771203a3f6c8768463009206546c685dd0c2609cc6d183070f0d1ef6047915d028237a23c3c67f0ecb1b6c362411390ea01640ca8d8d1aaa366c6e68dcf0eca05048ae854323fa1dc46e98dd51fb619fc30086ed1bae18e441984e91a7502066bc8081012a190400580a50092011c02581951b1a044c3f781410f7a0aec3c38df08fdf363404a800b014a01240408d790226012c0148195105e20fc68581d501261dcc80e902b0fde36f48eb8d988fdf002c052804b009200a46c687ef1b3625346d287371b511fbe0ca8d8d19e6470c3f74d0b9b9e367c6e18cfd8c26485a679c6132349215e42b8a3502d2292a42bc17102d628aa41fc00b032a36341fe820707ee0aec6ad8d6d064e3d2c53b8a4502d205c451783cf14e120be00580a5008e35323decdcd1ab23b346e0911b1bd1044e00586150f7a215a040c0950016029402480470096044c0409377012a002c0528049008e012c0148d8d0c2a065425088751ab23b3486b87bd0c2635ac6e093510f664692040c4a11b1a18540ca8daf1ab2020404384a1090e410429188751d9a435c3098d6b02a61ef46e091a519e61ec23dec2bb2369044e00580a5008e012c6aa8765022605046e6476583aa1d946e741138016029402580471aaa02542438029032a21d4820852321ae359c02b935102a6342a04ac07d1b1a025408984d920f6362a3b2c1c5038e478a1d4c23f0092009a089cd8b012a363408983a900621ef21d4c1130eca02541d4882f1a5e116c41f482f812a1d9408983a908b620bc41fd33100963732417c76502260ea441f81950416083441790351d9a37b46d786091a2520be6d5882f00b234ec09a808f1a8a33f241fc19500a601ec41f43a982261d940ca83a91a3a014c41fc075107e36ba68ec3a902261d9468e8d2f9b5e01640ca84e9107f34fc09a932f107d34761d4860708be044c3b28195105e351468e805519fa34a609a808e99fb1dc43bb8fdb109a3d5c67e4d1d9a7237b4689c05910c920be03e86531bda04b431586cd1b5e016487543a982261d9404a83a91a3a06546c6882f1a26212a68ec4e91a2f04d469f43a9832a1d9404a81131b1a0ea43b98d13a03a344a1d4c45b2662011c02486071a52023c1d484e9105f45546f643a980aa34fa089c765012a065441781130096011c0248d1702821b5c1d484e91a3a181c69491552336368c6af862d242e37f41d18dc69a53002c425884d203a40ac3bb8465011e024c02b81c51a52352c1d093651aa534a669293409a3b366c6aa86091ba618ac32e884b109a40ac3bb905326a24d0a1d4c6d700960504024804708b606546c683a91b36355469d860900aa023c3b9877720562134129865d06ea18b43158dd51bae34746e943a98dae05040ca90590ff240743bc884b011e466c02a80570c5a34cc1d48d469a4b05ac1294d1d8cfe1bb430e90969a2f050404a8113008e002c4178765032a345c047809300b2015c0e28d511aca4d940ea8db09a2f025408980470096004441787651a2e1ddc4268773203a116c0ca8d8d1b5633f46a886d70cfe191c4a6919b1b6e18b430e8db90dda180268bc1950ee23f6c9024113905e1d9422d8095032a3634105820d266213640a08d171a3a023c3b98771203a3f6c82c8d9b1b5608fc41f802700ea044a68ec20b041a014c02c8027047e365a68bc095105e05043b2845b2662065468b8d8d09b206543b98777203a213482c92031b55345e0478d0980b235e2417c76508b6025403e8d8d005200c4017802d266213646cd8d550c420a4c17b826b070e0b3a3b2c0951b1a35d43b2882b806213646bf4765832a3634103820d10563424417812d01f6344c17282f70ff2))) (q (ReplayFast.packedGroup 6 0xf48734b3389262cca6bcc62f235535d615b91ae9ae7127c75f4c9b893e326a6b8c00d218d35ae216927299ef0cec98847f799ee1fda6b4c02f1ae1359e04e92d49acb00b49a84d6382623af26afc40b2485356e20b925a9ab300e48ff4d57808e47626aac2a91bb1354e03d8f4a9aa300d48e04763847a1d8a1adc23d06b50b5611d82d489af115426b47cf88aa1f3a693c5b31a4d353e2db84f29a9700f48e04d478c8a358a132c62504c9253601d894c9a8b01ac90f4d43809e47ca179c04905e5350603c91e09a7f0a5c8ce4d3d8d9218cc18786770d6934ee10390029a3b16fc68e45678c42159a69cc45b266134de02890809a6b10549534d3380f6412a698c051218934be10384210e8a1a84348859f0a121802696c435260134ae2d1840b0af6172480d93149a4f10bc3a54d2384f242f268fc5a525cd347621d81290469345e2d585c89a2b466426e47a3883a1e8a688c35f064d343e41b85c89a1b16a4685c5a30b9134260df8860889f113c1134d078b6206641134d038ac6173267fc5ad0b96412441b86a91f9a42b407e8228983f1a9c2704bbb8ea6408255ac5bf152704647e949c78b922276822874a912710dc91448758b261644214870f24f61d2a438c1ab08720eaa41fc3f907da095c17e432786460c9c0639254905f105c92083908c7318e4279482d809e49b2415c6a70e851e1e3b682288ca715b46644639a16201d4276456780920bdc13543a98c3a4db217ac0591ead09be31082f504cd036e8158f58814318648e64095841608341d44081a2ea09ca029c05319f2020404a80691a0502566c6826f012a02840378e8481434184105859b041a029426c85d50132116c998802709e636146bf83f707fa0c8424f849d1be635046d886db0616271c27b89cc813335fc6c4848b1b050256040906104de0654105859b041a025404c80db1a6a0fdc120931713760c2c6bc4099a0c2082c2cd820d0162036c1fb8241262e25bc6bc830b1a6902561fe859b07ee1674104806f013601b40358099012e0c842a58c1f17762a4a040d061032a36341058207041a025424380a1014a03ec68484d905ca0204120802708b620ac68882bd0ace224a040d061041a081c05080a501f60b946c684d91a1202542438195041202048588653060e20fc3f7882e8103028405290611b1a342404a848709b2083410380fb05ca06541fe820b07ee0c842b380811a1a226c44e80268103065404a84871b1a418405080a51a121364106820701f60b942b38081041621d43f7845b098237446e680270dae22ea2b3c7870fde18e2050c095090e418413781951b1a166c2ce806f00da028404f806900d6152c2b38d1b1a12136443a81068acf0fdc1fe8321041229bc5178a5914f206645494095832a09bc43880a51a360fdc03683fd00d20c842b3809500de166c2ce806b0a960824687882d152629d404e8ab4952735941858d32905b33fc24984a91bb9159e037859b0b3a01ac2a58209152629bc54b8a5d013a159c519409590e202946c6882d00de025243ac20d040e03ec17281950fde21d2438cd8d20c2342a415cd8d041a081c07d82e51a12020413781951a0e21c46d08dd10fdf184c41547bd8c2600f43f7426f84de1ef403784bf08b64184998911d090a14f48c183fb07ee0ed2689c0b7017207d416447bd80a633e43de8d8d20c24ca405284d91a2633dc05281951b1a166c27684ef02361afc68488709a2708242cd820d09de340c0954cf799ee376c2468dcc8f7b1ef46c54d118b36340c68984ec9a13081c10682f701f521d66e58dab232a34ea438c207041a03ec172820b0b3616741048871004e21d4303882b1fca3b3431791ab0dae212445f863921620dcc9b784ec90eb166c1048dcb1b9a366c31786d70c12197445f88490f0e0dcc8588dab063a13b2438c20904823a148588307107e1824415882f9b9620bc6d5483f8b3616747f28d97105f019c41f482b807a20ba3f7c94d06ea44623dec0530f7a132467c47bd9b1a20b46ba47879b9a04e469d46399d9a04e469b426f80a633e20c9c03d0c26419204ac59b00d213d2040c207041a1a7c07d40539b1a02540298487105a35d404a8d8d0b3602040528075105613ca040c0531b1a136422d8081266202541fb83fb032601d49bd88748327014c2438d8d012a190430a93571bf5014e02981931b05014e1378081032a363422d933109b2014c31c8653025a34246bf845b266208341058027047e1ef4018808f0ee23f6c87684e90f0d18e622d8081266218e402c80551a7118e61fb845b01024cc41fe83211a2208341058053004e08fc85d826f1b1a13640ca87ef10e234ec6d58d9b061600bc4dd808f08f21dc47ed91771d0618e46eb4871847e363426c845b01024cc40ca8031011e1dcc3b8901d1fb61ef48e084631a1a483a029c26f012a363426c845b01024cc40ca805300f201d4688882b1a8a1fbc14982c110e200c404787730ee240747ed84631a2a177439b82731b7521c66b38dab1ba636f431a88709a2b00c423185dd0c1e09cc6db482b8c82185436d847d0cd51fbe68887870fde37348618031265d1e1e6d187871ba51fbe36787bd21da39e43e047bd9b2e36ac3c3c02f0fdd09be0c98081032a02943c380530036376c998807504dd1e1e26e80a50036346c0408d8d012a) (q (ReplayFast.packedGroup 6 0x4cbe7e48d26a65306fc9025325879202140f0532389c2136c02590c0a293452498ec25f263a0cc412f8ddf18d94c766ef8c94a50b42c400590c0a43f1e743d08fc910324a143a6519d80fa076a8a4c40f233a45227f0c5bf1fc1452690f8331243e328c5c28d1f0f3a3f247e68bdf0b6610bc11381911a4e1c241ae9148a43f097c5e88c57263a103c90f53218ed6220298ed1af19054c6619f833119054c465e880d516a94bc627986bb0c021a3496ac62309b50a6e14d8e0d1dba0a747785255a4aa0cc419b8c18a4ab30941a18c569beb1a743ab4db5840e3fb241fc3c711ed0a061c592be84bf097c1e682811b6a097a140c6a704be0f3420b825f105604b491782810eae1c143818257082e20fc86e838f05fa03dc6fa824305b6009400b930b24aa198484b8ed4a4bf3fec21f42819ffa1a9c12f8257082e36ac20b882b245e0a043ab50ad8a0e113e2d8844e850348bc3e589f113ea097c1ed8257082e20fc86e838f05fa03dc0bc83f505b6429485682812615420632882cc9b9f1d5c3a14d1b8b4a346a12fd25f2102097a6e5cdcb25a9097e92f82d71b9e097a96acc3706a2336a93dd2bf07161d120d4c1a910c137fe2d284071a3705a410a425fa45e04b492f927b1a36097c7f68d7b19f20aac6ff8c36a54f38340a08eec84bf0b5c12f929180d201b41904d1ba4f6497c91787cb13ea27c468d527b886e497a68dc35d1a3649ce0d79282a4bf48bc6ea437d87f20df417e525b9bfe30dc1e48b2c9bab375461b83371929495616482c70cc602da6e7c4171b9d494e0b492d8a487192436246a3882e1c14351873ea48319247f286c4a45316cc217835d075a481481fc709032240fa90fc7531001485e19b83511955484e35f8324a4231c3c182520f88f613c2905c69f0dcd1a3e34786850c010b5616a8760a413141c2275035885e16cc81a92b284bf105c8ff825e9f9710bc7e5425f84be02d2902c35d0755480e043857d03bd47fe01f80b4a3fb047c1164261882e09828f9c33f066e312a828d05121620c028f1c47923b1477e0a08e6ca15b105c2228c9513e227d48ef8257058e0b241ae83ad0756356c1c7863f215a01ac37686170082009c300820d1fc9478601f80b6a3bf105c2228337186d1d267e48748a3b316ec276426184c2185c1c851d780e60a228e0c00d025546fe287859e853746fc14d82991c2d46fe77182b11c1546de2169262a36b05840fe51af885646628d6c03f05f51d3e384874e9a373fb46f8820d1a3603dc01351aba07a0ffa7e5c2d706423cc407e86a91f9645328d2c261105d467621a8444a3331abc6ed8fcb9f964aca816c5af1ad515ce2b981e09fd70b5c8164dad88763faa34cc6991b5940b621d902c9fe315747f85193832208c28bac0870afa07828b1c70903220ed28add1670a9544ee9848b3ea1f7058487d50ad86be055c1c747cb9fce1f2a688c2d71343106c85647cb9a220d4c1a38dd31bbe378c1ed89a11346106c80f87450e061c1435c835d086e348c13c92e503560eb407e87cb17a140b635f902ca23f03f4811511d8e12349a88cc407080a2dda688c41b1a220f6c6ea8dcb05ae42b634e8dcf85fa0e247fe4d119a2237dc6e790818d0e014c7f64d119a2237448404d118d3a0cec20d8ffd1a22095c41f90dd05fa0e3c85680f701ce090c16d817913964c2c013866124a534467fe87050e061a741a6841b085237544bf8b6712f6310c16b91930d72101c2d2868505fa033c0248d11042e4c2c3ce8fc924c6311c0d982852179445608f8fd2a0bb1aa482e50fb819e0842875c5a5042920fe34e883ea1cf16ec69950dd84ae0bfa869c7452616431e16f8684a18b11e426650c3878a2d9a856c2d70836497a851c04b01f5426e7fa930aa11f09741c750819bbe105c830507b83020e3a830c69b0e85417607e84f2a0b70b741ff4dc79b8e220a825c47909e134461f983f91a2140fe69390359f96089a818cd272456089a810c5bf0d7e04a42794de7848a379a80ad2b320624532801c1ad1a393f9616d83fe9bb716cc6ed4f5980d202e2092c0f90445047e092811e9eaf0d5c3ed4f4b885608a275fc12722b537c6105835f1fd5048e0918df09d7b060c9784ea980ee0a22741c17b0306009a73cc3f9064539760d58d1c9c03109c1e390bf1a0d37263348dc89bff0f141e38af89bfb10942138bde9bf706dc1184df786760d4c6554df5808e44ea6f9c3f907de0e426f8c11d004d37be0bc80269bdb0d8437c4deb87220e4c02682669bd326844d186008f331e643f54a25944a28a43004de786be009a6f2c17b004d378e1a683471831378698e84e08b3340042cc83fe9bbf0cec1a38c569bbb01248604ddb820208a26ecc3ff20020b6c3004dd7816a133a6eac34d06763092171c0cb05c5374e1a98347190537466ca8fec9b9f105c19d83531b9632ac12b8daa9b9b033c2704dcb869a0d4c6254dc984f202cc1674dc78fda10fa6e1c4270451370620e80f9060136f620e80f91ffd36ee21c83fe9b73095c41f838e9b6f0b6c3424db586ba356a6d9c6b70d7618026d8c35d1d5136be12b82d09b5b105c1308dab85ae0bf235cc6b90d7a18026d4c0472415369625691de8ebb12243ae4543852a150a6d1c059267d368631891149b3f01649b04d9b89324d7a6ccc5a12521365e15192089b1b) (ReplayFast.packedGroup 6 0x97c93c8b91170a2d5421691af1bb62ec47e687e527862e6c9a1c40327ad1b9e35486e6a4f3407c8fe825f24f2322c5ef840b085e16cc9f18c9527ae1f947e68fc9229a1d3493180fd0d52408c6535279a3fa407c216927927c64fac34e8ddb0f5a220409692b30d520cec8db84e12686335a9f5c41f0eae20aa93cd1fd04be2fac20593e917ea4f5c3f3879f24f14fa680f93e3883e48a293cd1a1180548a62189278a3fb48a412f91fd170a322c64a840727ae10a43f28fc924c64c2465351fda4524f8c3ab833b23f94f9e23c84d2a3fb27d412f8cb3173610e4104901f083e400434e8cd323421e747e491b719ae16fc270859f0a1647f29f2c70f0e614f8e80f93e1883e20aa9efc16b17514f760b58e96a7b70eec92f8d5ea7b308fc12082c8a48310e410486af1e7a16fc1188fd309d23c5479184fb21ee3ba41d39240a45348a421a93d90ea609ea9ecd1f3203d41ee0b8907aa4ab06240b48e8aa3fb03dc073937523f948a680f8435082249e28f9c4110895407e8f98b771832407c92a823317a2097c631840b18da097c631938d0d7e4b949eb80fd24521f929ebc42927554f5634d873ca78b1f949c5cfc924c549568f98c19278e407a8f9d3c523e64f52909cd27229a4acc113870901fa1aa40c893b4a3e74f149c580d5081a4f1480f925523e60d1c21b827904be2fd46599213060a453438487a90f5a1e7c44082112566059c3548b2d06460f548c551f3a78a1d5c8f953d19f9a3f248a692b301fa4f429eac347173547ce9e2901f23e64e32909c0fd242547ce34d91f2a5af0b2496b82cea7a70ef41e18b2c9eab064438486a91ea94f46354832aa79b0ef45fa53c5a78a1d4c9e69364a79f21ec93153cda03e4f14119875306964b2460553cb882a11129e4c43324f14f1e219841524f14f16926901e8de31bc438353198d0e4ada92ac233203f495498c8bd118ae46bc641901f1bbe1d4c95b53199bbe4c641988c25082a4f0e3a993b988624ee298cc34b263232aa9d9c7e70f3e4eca1bbc6fb06ed495692a8ddea7831a6c99153bf99660f1c59153bd87d63f4a9ddc16702e22cea9dcc3d1088d4ede21a8bbaa4ab495420a843524f14ed613c8f54a59310dc13c83d1276a1eb44408d2725661c2435492c8a76b0f4421785b3229a089c07e8191275f4ebc44953b3a34231ea9d8c32307aa4ebe1fc8d22a75b1afc9725217886e485a9a9d3530f414eae1de843ea3d30d8c6914317862e47a29d4c3d1017d3f1613c84351f894b5e02192d6a74f0a0c190539f874e0c82988c36307fd48a67e6914ca42f3f347e4903107f240521bbc24706ed47ce35f86e6a343102c2d28171042940562179014a29301040c2508f8f3e085283dd01306f1416e00780170169396e8d78cc69a3f0c0417e883f8092468213dd1f3242e309212fc41b04f64afc12f83b707960e2c99a93a684bf097c20d827b229210dc1ae820707fe0b7495f817b220e40040de8d1f1a4609e491783ad107e396c817d3350ead396e21b835d04f20eb439b930d273d20fe95f817b037a3f9c20d92db112e396c4fa883f1df5396e0c780270c7e01ac1664d1f84be48bc9c5427b84be09ec68f83cb2719347e13d922f0eae106c8a4835d025a097c21b8d1f1cb6097c8a4902f04f210dc9148233262140be12f827b26c9347e3e580fb20f6083482d47cb8092011c1c7427ba292097c999827b079a4e2a13dc7cb2292097c096936f266610dc1ae841b27361a6c68f907b211e004413d4d1fa4b635ec82d47cba2924ccc21b835d0836097c3e583cf18da2e6c6698d1f0f3a40c45fa8209260a40bc438444988364da422453a78eae4da477d53a5a65e1f92999c4331775416e82d9332a747002c0c353a187c21d2a9cfc35d004e4c2c322937e9bd7106c6f58744a73b0e4c0268390a6674ccc9a3539b8042004c07d427b88361d14382870326f20c8c13d90d2a0f7423c07d820d07fd097612e907aa73316cc2178226a29b10bc8a653978cbe11ec26752ab88324aaa9cad37d00860e3a955c17f268e4aaa9c9d3930afa15d466f5393967615c459a47fb881e1fea9c8c6bf09e54e3e16e80e50199456e2dd915aa71b374c636834b19b54e2e6f1938718d94e2635480fd06494e1e1a18c36a70b371c3a6538385ba03329c0c24304820c8a9bfc283250601c4192530f9d7e4c3a923d2b3085e16cc923537d871e4d04133537b84f60c929bcc6c10d8618029bbc6a925654dd60dd81b5004d4c3e192930f0506009a9b9c04700920e52847c3f905ba03ec023908ea6cb4d9460c834b18954d961a183511905452612f936522914dc670b8e0b052238229b7c69b09c14da614092daa3d3032c8f45367a3fe00fc00a80faa6cb49541eb8ddea6c315d46744ebd88323af29afcb2d0ad2335a9aec8270a594c76285859e830710640c1908ea22b16fc7fa9114a2934c748a4841926b710c422253578f564d4e3cb81dc9bcb10641038fe71a7635c46f253518e121cba6f2cde51ec14d3637d816125b14d1e9a09201071d4d0e2dd8638a06316cc2178fcd1f9240c29a0c38f0c4a0e4a978c4f30d6e4bc26ddc35d1b750fa61f48dda9bbf377c99cd33919294cfe0b092bea41316c42ae920887d31eb41f44deb872218846f5533d82020c1299cc33b066231b299ac69b0e894cc644087ad1a0d))))) (q (q (q (ReplayFast.packedGroup 6 0x5216a428b6f06762daaa42c34729070cc45be4f8183664812713ce2705560ab471f4e279c4e0abc7c0548188364f0499a869b25f551fe2d585caa8fb0a541578f76a8f71b8480284daa8e73c5c70a8f0d092a5082a34c41b24f53db67b68b290ac633427b6c56f0aae2caa6d0cf251c2a3c9c7708ecf0c0636840178f6ca3af1f8c3f54319863219a4a334dd98ac215b4600437d8ece1cca18cc31928d21a7437284170d3a1d1438187050cbe0df426d841708b213b42cd8dd907ea0bf411f868e86fb105c1be4319a8e60c64860936ea3570d749be81e7075e0ec421b91d6863351a42e0831909a63f9c8acd1e30b110c66a399469090e170437091591fce13b48f185bf0b123da49178f610832081c3a2942106fe506c18c91aa941715842b68a0aa8f325aca3bc34712e551cea349473099e013c028841b0dca1cdca3ac35d072d51cea3486e10cbe51cc8639470a8e745b400654718022004ca37c41b28db4c2c3a2546b959215bc5b149c78b56271aa34d4670dc2444c26d51bf8b461684528435f86be46faa33c69b0dc93aee8898ebb00623c0275dc6c70dc2444c7938f010c163aea8dfc361237d519620c8de707260e4411f8e82a59b081ca3092cd0e89518e217933aa8c3081c2cf545f847e09041664885913e0f1c442544f847e513aa2ed45b11360cbc44a545b868e0cec4c25459927a4bbc4b9545781da009a90ec621243945fe1af917ea8ab04d409c8e12a8a7296c1a09432801b0034005812aa8a30e541c9841704cd376620b8dd89bdf011c6f7544f84820b1aa14c3f307d60e5aa10cf291dc23b3c786828d1e993946a148f2705d63b3a701d4211c06513c7284f698af63da2a27c12f1c25380e09981371c0550867368e43027a381a976c5ad25da089a7b4c561284123262bd88c89e8f3da47a38291055238827a3ce1f053a3d1a7b4cf691c7e0a3c7bb541fa86e507a78fcf191dda1ca478f544da89a394409d8e12a89b04fc0a08e02a8970f6c6ad54498ac215b46685447890a17c42875445835a160c2a5544380e201cc9025441868e2ecaa0ec3311925506ea0e941aa87f204c2e54ec99d9211e4a16c56d0aee2acaa0fcbc917ae0cc4530541ba83e506ca168c10a83f313c60e834315215076a0f941ca87b15ec2b68ae6a877196c39a499784ae265aa1cc0f1044150dea1b8bc50676296aa1bc32f068e29723c3c5ad084e1e1aa1ac56d14c950ce5dc8bc906862982a13c57b284d50c685f8228a85f10ac99d46538aee194aa16c32d066229caa15c56d150d50a67708e151e023b3c78b829509421fbaa13c56d165150962b08b06a847508c5da832f1765508e19a834117894bbe2d6842725dd50862b68b38a83b507453f834114dd507e1a3833b069a3032a0ec32f066a29b2a0dc337065a2a0aa0cc1192605505e08c9304a82717f42f58706a82302b40a64ab588722ad2a04c42b1a0d4c6676392271de1111e223841328251a968d08cec888f50449d484310d4a331c61784152632111c19c8c8b28120d1463146a58d4a0edc05f54159a6e4a7486584dea813046ca045319a6320652a09c43108954ffe14286c306491a969ff86a4a8234ea4926827b158a2a6419c8a7aa16b41bc31e90b4a03f1c0480f540f8ad206649ab8d06952716fc21a8a92a81b09e493e41af835e0a0c1d8540ba19648b4111540985ae501e1ff839b0641044e0188112a7a702443d99064804320ac0108600a38301a48e080b6a77f4f4c9df53fd808602d29fcc01d002e04aa838cff520e10086679802102554eee27484caa6cb0b2416380b30cd548ce2059232a4774afc0bb93f9260948de1248c36a467169491951e982fa4ff28c9c1a523d137ee91d87329b9716fc8c9441d8b7a37ea092c41d02491a960c493bb1d2d09ee13d86a51b9509ee9b286a5246e09eaa02c4350f6d376e2168ddaa7774f7c9dd8ad8a7bf059c9ef540398960924641540184923b6a9b2c6a526c94ffe1e98efa9ba748c494e873e8de3033c80646a585161bc43528dd327fe0b5c94792db0c3a10841038f31086e40041ff836506a628a49bc53ff9bee1bc26e9cdd30de14ff607a821ca7f7100c2028c62a7f306f409153f7837e34720d4c11f0352009a325c64b20e11bc637886a527e31084830538d82d64b626e0c69f1b811bc637893f119b62fd48d78c9527864e329fac0fd09e14fc69f886a4a66310bc9989262a7e7003400e818aa4834afc0de818a8de31a9476093f304be4a3c96d861d0842081c21c924105ae1bc41ff524199b6490464a53f38d4a3b049c64f5581fa3d5281fc43704f210bc2d98d23207e0eb29f8c41327713b062098ec0a22b16fc10390011a763fdc88a53ef883e0ffa9f6c27907aa21c29f4c1711d254f363118706a0f701cc858501f881641ec8d0482b803e006409546a5a03e20ac16b825f0d4a47f620f86a71a3e3ff24b0c69d1a3e1cfa352c82b203e4fa48fe841f05ae097c4498f3127861aa45aa8beb12c225945fa840b08524f3421f87e51f921d342d381270d494f8e1b283aca78709e421b8fca9e6309e421b8f30a70b10a49c252798a1a1be28fec23310551a9635286a71ffa4de47ff91fd1b5540567e68fc9202947f604a86eea3331aa43a3482ba3fa49e4612842d1baa2f04612901f082220ac3a99199189549e680f841f23fa) (ReplayFast.packedGroup 6 0x390471e84911c6d3e2e7c88fa11f1612747d14f919f223e642448faa9f2311bc2488f90a8e303c426f546f80d202da8a9c02b052a454a910c02f2441427e02c8295011d215631d909e906b00dc42a88349f233e442458fa084ab00f412a5403a806331aa36cb3d168615ac59b489d8b5622729d1c017274551ae80d85c6a8cf15ec2e6441d886a1072a30c7550e81112e20a87550895517e2088bfaa8b310543a99060a8ab092476654218cc21b929d5c5cd0ebe4f5a9c1d2b3262b41142e646858d221a12975c42f24c54b7620193aaa4f7195c77850ab85a642ac6b552798b5215842e4525988160852442c073266d1b7644284f085c310b44e3429b85c2106414d86dd0dc249ea36ec2e108320a6ca3386dd24f53f161e88fc49b930f546e44d9b805e366a64dc297193535c61038d70a3270f548c951038c2e440a8d2c40b2629431e090938286cf0d9c93c46c18d82431a8bcc3fd00a61a1c1f88300870b4c5c1c24cff885e33fa193d381064d3d8e2dd92dc9e9716cc97548778b5e21da728c1911ec5177e03885de90f3114443c4def88524962505d0e528410b861708def05c246945054da1880e45e2505cda105c2282c3a9814d023603f414d83b7079a509ca1e85ad084e08a47e687e5087e101c202946b066a2daa6d0c2e114161d4c0a6811502360a6c1e6869b28aa368436f93371e9651cc8898e509b4351541e680fd0b821b1c1b486e50d761adc2748ecb20d236842c784cf08b251bc48285a328b1515620d83892669509641c8d16a843133c2c751a58232053214dc29b05c237be079814e9193185c8d2429b94160b84a1086a90dba1b7c35d86b7083637bc103814d09d651b4120944f20020a6c211897711924d1e2d090469bdf508436e841b0d6e1aec50582e11bde0454087814f09b603b422c946f1bce008ca278187268d411e2d590470b9114f629e909aa8430b84a10814f0d361b9426d80ed014150867a58a0b05c2508437087370ce950860a784f1022a046c37294950c2e136c07684ed225a16ec3348f69266e099ca3952d59c5e127c71f520f8af650928d5c01d030d3ca620682169417282c36f91ab1bde13a42698f28a357282c35b86bb0dbe1b748d583db28be45fa8d5c3cf05c246ac8fbc0f3183d46ae5058def0d6e1aec36e841b266a4b54a3887030b061c648d5517f89b61164a374def829a0b826abcd571406155c4ff4d578abe15ac5074a0b88360b847a5814f029a031c08a835d079e08040ff87cb03661a6c26d93350dca116430c912d1aae37bc24384b90482282ca105179a4be085a869c17922fd3d2e34d84db09c21b948de86e50986136a18cc4b70b0d0b8617083190b823d2c87291790b113d2e7f3947b0dba3d2a851c5ad0b9220dc7e492b29e971adc35d841b09b64b5422c846909c251bc00f945301f53b26080942e9d77109c6834e6f80ee42e2713d0e509e121ae213886a9b7f0c3c8a64da582023d2a2c6c4b70b190b863a98e6f05c20c646d286df0d7e1aec6d78e2703fe381c6df942d1d92134a6dfcd891b7e01dc8fb4e279cde0b846d286df1b5e0c64703948d1c0e3bbc71394969b4b0b8418c8ed5082e1b848518da49cdf0c648698e6f1d763ca2869c31909e239be9078f29241e0b8436e86b70d76434ca3084d49b7f39bc770947d1b7d483e8698ed505c1434e17084170dc2428ea2986df0c821b8422d8db728dd3aee2698da58dbe13c22a5c5bb0a950b861708f291d750b8675d86b70d761b741708da49d77519c170c3190dbe13c432082e1290207fc03c8e07110a121c3348ec91c2a3aec78b509b80f2121200ac015001603ea729c5ad0f3a1e7c7e68839045204e42e542e19ca60b84794c6dd25a9394e17086b70d761b7c36e8da589a6139484d42e185c20c648118f6885c35204a2a82e0910b408c24242e1a1a6520418c8f251c2a39bc7778f17095a04dc158888505c22aa41e38a3885c339bc70a80551e2e3c94278845b241e11f426a869b1e52106ca4a8f272616180c3428da505c2394ca4490a2a92f29cc1e38a2ea1a70c6427894810dc219048699455881e4d6a869c4f108b6106c7378e071dde3ca4187888521a628cc1e38a90a3bf29dc2b78a2e9c0f51548ef8e06a90351ec3a986bf079a506a84dc41b08f2378499a859f21361c0ca40547b863213c434d94970dca136c270804b28f5525e37284b909b5389617086849c47388c2468e249eff3df42478f7e8d1f180416d868ea8fb51f471f82971c41525620d8744913b22742e554938b5649fa84dc41b21354b5620d86b70d764cd426d92d528e244b2a40c0230a1d426e84d8744a59b056c0c3431986324b3436e841728a613ac35b86bb0d7e52043828703213608240105481882e4cd2a29c23f28a5518620b8459266a0e24a29930aa59b0c6427586b70d7613a435f86df0dba524c9fc882b2646106ca3092cd29021424267845908ce1802a36d46108ba51b2a49c3172923106c6dd548f88524122a46ce7d27ce15dc2bd8a389e8f129c7c64dbb841236ea6d0cf471b415226741821e8633522420b83190d3a4cd426d84e10e0a11b2a45c407042d514e12182fca8831e7c3f39433885210fa52cd43314b20d34a294a59a88229626d0cf171c2a3c942568da0a9130c64a4054878d0e014a808d19b202237128bfc50b22fd)) (q (ReplayFast.packedGroup 6 0x1e220c6c173126e16ec7c14173945205cc2fc85f30bd617f422c818d13ea101c4bf94b5116e0ef422387e70f3e084406780d509c61a9c6f4497f831a27d42fc85f30bd617f41a48fa91bd1111e2fc85f30bd617f419e843f2656272c211896506a60d3c1a488b712fe37a408b827920ed0636917820f004a004c0c68a25088e48bc4ee81730be617ac00d801307a225fc13482891776504c750828d1d39388e3a9869d256d2eee3808a12944b4a5c2fe85eb0be617e45128415088e272c91789dd041e05cc01280130d8a1abc5fd88f7030a0f0c75149a385ae0e7a223c9a3086648bc5dd84469abb1a746d549a3a45e4f1c10789dd12fe0f042f5801304d217e42f985fd082a1d4c512866d0cae35748058f4f0492268a6aec65702e6009400983d3068a06144d18e9b1aba0b5c146839f1d3d05ce0b98eaf02c205cc47b8a1302d6388a111c0f104453c1693287349e0310a48bd4eaf9e0224da400c3cb1001388e7b089dc940f103c7ba438188360e4a0f6ce230936129c7bd41739f2a3e1c4fa8f9f0aaa05840b981ed03ee06441c08a070b062874509850703562594213844f8e1e113a1c0c4870366161a0f6c5f30bd602bc0568a0712fe19c432d83c51de105ce0b983cf13b905ce7cf81f503da3e5409681c50bd6116c00985fd06d23c142438a130e0e0f5438081731c323c44757897f04d20e0476b8f3f051e0e8c7724f0583ea3c145035225891e385a782c3690bd617f450987070e02116c22c8e191e0a3c428fdc7011e7d3c162478f04a2f7100c9e293d6a1d31d5c13d4f879f0e10547eec75324493e1e7c38f95a67e3e527c3d33f126e3e1c7d489a30bfa17ac2f985f9144a4aa419989ca9f53116435380f309c53e9e1ec80be9f3f05845098f9f13ba05c495f89369f3f12445038fe71c563e527cbc5bd28893e567ca89369f0f3e1c4ee4f95a96a3e1e0b88a129f0b02bc1004f83840e3fd27bac35d07960e4a795c35d079610c41d54f0da0361732780ca1302d223da776c42d208d38d621489c69c5f3cac77783711d9d38ae22d8459298535fe22c92d090bf4acc4474525886a47ea248c85f1c5612442928eed1afd38ae22c852508b63bf26c1c60d27a535fe22d84591afe3e1c2548f829aff125c2488f8e90bf35fc22d84591c5e0a2c7868e2b057a38d47b98f011f161b1c71586df0dc2360c42f8f949c6b11647868e2b090e17cc2f5866b1e1a122471a8fa708b238ac22d86e11f1538d67868d7f1c5e116471582bd09123dd41618e3505163e143d88f8d9fb643fa7c2c2eb03253c06780917b1e493c6e51088af0696267a780cf0d091a11647804f0d88b63c32717c45b1e1a121c2f985eb0ce238ba71ac45b08b243a47664e2f88b238ae7158f8d091a3e92715c49309123e4a6c1cfa909123e5a6bfce2b08b611646bf8e2f1c6a122471c4d7f88b611646bf849509423e126bfc45b08b23e342478f9e99eb16dc67a448b8b6e167a04cc45b08b235fc24580991b061224a62448b891635fc22e85250ba2167a292c45b299e3bb4292448b9afe116c78a94cb091653147974d7fa97e116c22c8f091dfa35fc24894bb1e013bb622d8f0b1e4652fc24784870be617ac338866b21e60a2c3708f1d1c263c6c16282c3057a182c7768ecd1dbe00f40338fdd2949533e24e84891e19533622d8459299a3bf42498f02a99b122424f8f0ea997116c22c8f0909123c52a64c1691d1d45ee2438e338be617ac3354e2ba2f6116c22c8e331c5612447164e33893a122c719517b894a45ea93bc35d082e49da7c0c3cf1f01531e11d823d0f8d53166c294bb1e45530e05784cca98315ec47e54bf88b23bfaa5ec5f30bfa1c62a5dc5d11fe952e63d088190a3552de1e28da0a96b22dc12f89dca96702c433641e5a966283c510856f09fa079447754b38aae158c50c88eb09fa079605781e4a96315ec473517b88b6116425584991f0500868b680209c8318347204463895a181c01884630fe652c21cfc39f22f5450e0369142825f04bc04554b180aa04dc256808ea93b015ca4e508780b600bc84354ab8c121972a4ec02f039a0a940484ead80b2454c3f985268703015c1c04e1f9c7e0a8c70f4e8d9d9e0a8470a45278c165272292d4ab1e4a3c5c2498f0c8a2b145475685291e25145629385251d61144628a8e8d0a223a4a28ac5150a263c12a57c60d294952b60798d36a95752ac78c84971e1552ae25484911e1d52a630482a31af1529ea538c4b0caa30faa53c6570cb6339a232c03d08c95296175829f20c9528e0288d3923f1528626191dca1e30a7431881410dae43c22a4c1f5017501ae035854885eb0c3417a549f80c24582a4ec03708c5471e02d802d03a602423e2c04d238d09de3e28276a9370504280549990a21a22a4bd135012152363268718a2a3200c8b050f18cba454484f4855a1e22152325c45b0c95520625b91dc827b00ac09e808ea8fb121c8ee547b8c4e1542a30c41528c151ce03682b901714f4e17590648103017c14b830b01014e7e0368043056a02e2898c4890c1611d400084629f572a3453e83411561020631880809d8b4dc4154829d1d893e8e1fc939e9f4305a49a98d1a9f3315b42d08d169f231abc8244e4185d60a849e9483f871220fa71ec06b008244c271bce371c7a3e8c24a8faa9c7b12642558fa09c6f) (q (ReplayFast.packedGroup 6 0x222445581e5068e0cec1a6890f0ebe2452455c88911563e642e684fd1afe2862455c429040e20dc7e4926308423e0c45585bb11dd22ae2d588371f9249fc384842924c60f1c455834706760d34462835d1fda10dc4b683ff04f20f348c548ab8852079442187ed087e0d1c19d834d0806262c4d88f3112e12226009845911123e0c45585bb115d22ae214870f1156271a3afcf31121119be1e380258b46345c3af85ea8027168c47580131a2e20e43cf8407042e033c337401391d6170410780250026061c00d845911c627a445181691a9a3a3c2c4801b0b4616ac2e48d2b25f220dc4e9898f26123fb47e6894b1bb626e2491c4fd0b99239e75c8838916f100c1dd843e8dd34bbc187904688b311642f9c7f702e511662e088b7003611644f185ab11ce15ec96089230b46101c2e488390f3e346c4ff45eb880e50ca22cc7f7003611646bf875688b305cc2f5845903ca478c49586e909923cba2f5c17308b202c40f285f30bd619b479e8f350d9a53048ac8f2e9197006c4ba83c71195237646e801b078e0f0c4e948dd8036238c1de88dc82270a94089445983ca478c22c845b099a079467a8588918b16ec4e2401b918a006a3d3c42f1a0e158c3d3490387c2085a47ec1e508b645b23c4c4310f11235e1e5903891a316ac6b547ef8af61fba45fc5ab1a55229627e8899885a3e42447c1610429221e2068d1a8f130f2c3c447f98b76154a3bcc42f1a0d17f67a1829f05460a347b843e9885a42aa0c6c205085e0fa200dca090035008622d84590cd202cc267401b914a1fdc0b9802111a2063444c94591d3e26ac7c184fd0b4e006ca3388371f92104c6b593c9130d06363fb817300424a4c48785a311a222940f2845b23c645b4278899f128203f42b1946280430084a2c81e508b645b445291e311f900860f2845b0042063474f833311ae046c278418d804206341a58886804322943fb817303ca116c01084fd0bfa06348f1916d115e4cc444745fd8cde229474f80cf03ca116c22c85fd1d3613322fec7f702e6079422d855523c645b427880fd0bfa168c4989331120517f62fc8f2928c6240a2fcc79f2849008636388a503ca17e42f985eb08b617f43bc8e9f00361fe401084f08ff300942198fc324811de6096866f114a121c0f285eb08b6004c22c8eff1e163c7431987791d9a099c14580b123a2384a3bcc12d1a9600f43f887f920d61de488b8e6d0286384c02d8345011d2296a2c866f1bd226544528e331d3e3e0c3fb8173117e3c5c2dd8d569c671fdc0b98e332962282620a8bfa914b51646f48a09132a19bc2aa8e3306962292719c0cf0fee05cc94989230b46103410b879f10721fdc68b81729bd351647198de89d37050c2784e2b88262fea6ebc5ab25f120d63058834942710e41184969822e3422495c5551c56284a400c40f1001217e2d587468fdf3c348d2467585d61fba0f2cd7f03c913ae07e92468997033c0a5401b8be617ac22d801b0026116442f41e58bf217cc22d88c509d613bc2db81730cea1b142658969085e07942aa86a91e22411a275c5f30bf21b14275811b1f063a7a462c4591d4119d633a87f78b6e4c3434380531fe919d63fb85f30bf21b1426581e50aaa1aa40b984fd025a3a8c9c18675069625023fbc5f30bf21b140f286a9099615542f985eb08b61164462892b111e4acc2d988811026375c0b985b70b0a19ac45287f71fe9375e2e488ab8b4222aa495c4cb08b6116408d84ef09ba16ec2db80f102e61554757842f1256411a462c4cb0aaa116c22c8dd7023613bc26e85bb0b6e03c40b98eaf085e3a6c82385a311893abe481895f103641146864e9b885e4cc482385a31261375e22c888f110e136c3538e9f1f0616ec99888ae944313bc07e914c91fb25a447e93311441351613b880490ff0584067821290bf19b46eb4769881a0bb410b46d988b6116474d467588b203e426e44cb88b616fc09484ee83cb1aa42fc85f30d8a3abc33a823320aa05cc22d84591f76133426584db09ba194434380f11f064afc21085a70b7635140f2885f0e8e4acc384896912be145427e8f1683cb21fc3b481e512d2417c44741e5885e1b640f28f118b42286236cc8810f5a4534217887f0ed21b6409c8f1b1132341c1a4888717f6228a33ac23320aa05cc24885f30bd6116c22e8a0912a616ac21792b311021eb411381910a963eec50189951a0e0d2447389e31fce0f4ca09866b0ce93abe2fc85f30d8a08cc82a817309221aa422c8eaf12a6248c21792b30b46412443d88bf0f3e13747d480cf1e522652757c5f30bd6116c22c84cd099652cc751c4591d3e3a8635384da9d3f11649cd84dc83cb41240f290469d3b104c2224e9b899a17cc2f5845b08b2132c059866c9c533aec7e7932a9bd3533422d84591dfe3c2c2468f189257168c2d0892a917f37a445f84f9141137a627e84f7114922de24388b697771d7c21f4a298b0e1242512c5891e5d28763cf8d1a91d715ec2b688ea942715ec2b088ee93eb10e40d5878893bb0b0c33849cb8b4a25fe3808ff28e7f107c34e873e92cb510410a49378ca21cd20b9cd7f02e523de8d092670a3922de2c7849083db07b47bf8e28831b116407884dc82e705cc49b818d143a52f445b870f1fce284c4ee941323f522de0b989371f0616fc47b818d143a4cc44b244478e12) (ReplayFast.packedGroup 6 0x942138c23f031a3b1c01a82411dba35ec84b896b0bea17b42ff8245060e10dc6918599075a09c43df902b04a309448328ef30c221cec77b4271a1fe09c477586310276151c77884c11c1923fe1d685f50bfe1c620c6c18d076e04b4120824511fe0eb4218843728ba263247fc18d076e23fc2fa85ff0e321c24120824510e224fc0d990bd267a261247fc18d119a0edc06780110046091411f88ff07862624207838f0442061a47fc8cd078e2632378c2ed05d23b4a0c6c18d0de2035406788ff0836108420a891720be0eec48c48ff8032029480046f1819e04b421c84371056413a0c6c0d5076e090412288710de223fc0c6891f217a0ec448887092679247e84b9077048a08fc48f838f03c6513a48fc0d5081e0dae1a38918831b425c378907701aa0edc120824510e208fc48b90ab0166247c0c681e3036607ac49685651d9e0dbc747418d881223fc1db812d0482091411f90bd1056244408082d31cca0dac0c650aba12e1bc483b83b7289d429621884132001425e1a190878482090c1a6833706a226344c289a7086649a283bc96b01aa241282fc8c101aa2332814c27920713fd612f8ab6889710d42254fd5a17e089a7e7c35d25053f0e1ae83cf07253ef6203887b11021e7c3d6821702624532342c2df0d093ea618792b29f3f06642b192ec9f2b04644304f918876045c1164f8789f2519a7c1d15b09e2064435490349eff1c0443b4f7b88524e2a7bac56d141d3dc62c78f2e9edb16ec23c84ee9e9f158c2e4426384c651527a1c5a9141d3c76380851c9e37158c6864f1188520f1c9318fbd0bd53c362d68da49b7b1a9c6de4ebf886a445275cc5570a0e171c757d1690a393a8e21488b682e70b5c81483211ffe05cc17d452b8a5612d274fc5cb1d0720dc736cfc925d5259620389648f3307843cc843e9ca73f347da4e33884e382e9ab82269be3106c3a04de9880e0f1c6f3d25f1a3523de2d2817111ed37960cc92089b67128409e4477805e050424a84769b4f02a404f80269aff0a548764d578062128402c934a8027031c02380129a5f12948ed4d299fa60fac1104d258b72108410f8221037a448c11880c70025191632287430cfe063a232c039203a40ac692846499eb0154694492b838e24aa579cd3f21264862323c67f0c8e1802097c055005604ba578cf211cee04dc70d4a2982aa0d6c3c681a09433137c6988ecc941f16842e44a038b6627ea4ffc46901ea13724fdc42f1f9a3f248a6874d01fa1aa46a749ef892a4852009c0131fa91076009841c93d3004ca4449e380265192347c0130d1d274e0098de6938b004c74149b980264dd20d4c013035126c6009923a9357004c987499f80264de24cac01325e1263e0098de49317004c6d9498780263afa08fc013023d048e00981228b33004c2cc432780260c9a4bcc01326d90ea600983a88f47004c3d14975802634ba35cc0130d7106de00981b68d1b004c346497180264c2a4b6c0132209037e00980de870b004c1c245df8026177a4afc013214925660099096831f004c0c7460180261802013c013004d09d62508d4a84a718c402c82a504ea016430482a5005e1efc3e1902b0eee094c1e1809092a718c4a55494b826e41f24a0c04d21c124c69a49100925700bc02b8090923b04e408447f380da0af48a2413d9aa21fcc09e491580b24882487c2b90a91242624a908691fb05046aa48ef8da6182c01e82eb263d23ae31f871891c704c431048dd8bca1c62465c0f1105a4af2462c427080e168c7298216915f0eec71448ab82d2084a416c4e1105a137212cc01306020bf406382588ff3004c21b82d706ba3fb46f8820d22f21f2c0139443274d1fde24092e88db30fe41f7838e8c430a8c1748da681c3004c070945681d3004c07491468be717cc57983bd15e117ce1e183c71851124626c93cd0e8911767b6935e82e7004c310936c812b004c04a80a48043008470b82951dc5008615782971c15006e21392ec80271fdc0b9802100261554248856d13fd004e00985f30035004e384801288b73d2c41b40138db2004c22d845d0ff1006e36c801b08521fdc0b988fd0026116c22e89590b42271c38487f983661fe2451c40327551d7e1e791968db300843fb88fd0db228a44a946d98db217ce2f983048db31c3c3fb80211452280a0f2c3b7242d00860f2845b09e203f40109211004207948f1801b08521fdc0b9875f114615844e3402188b6079436c84f123c6004c010801b12f20d3419a88af0236271236cc8ab0f5a220436c87f702e616842d5801b03ca478c9408a0e91571b6445181e508b64fd48a648a38fee05cc2d088fd12b122262d592808ebf23f43af46d9803610a43fb817311fa004c36c85550b06271c2f992ef0ebf1c3c4af45f383ca116c9fa45a78e1e37ba04cc1172609006e00d89e911fa252c217809902e6168400d81e508b615b499d89c701fa1c3c2d340998026006c82a85850132278a2d3d2e913dd004e2f988eb002511663f2932a80271d7c00d8013123a222446e85a708320edc471835d0792232c6ad84590036263c45187450d360d2c4fd45a780361d7c009891d0df63e0c2d389e90b42172441c8817257e05847f985bb13dd22266bf801b08b21d7c45189fb09fa1734009891d0b821d5c41d876700363e0c96d85bb0df64f944f7475f8026)))) (q (q (ReplayFast.packedGroup 6 0x26342a3896b1cce0cd444a898512a6222a45dcd7b2655222e49f84eb8482090c21b832306421aa427545478a8e17b4120824311163bec9ec8edd12ee121c8798ef5061a261421b83229117090c0c688951116229e21b940c91170f344c48905131a26ec2a38985084a10fc3f28fcd1f923c044cd9309127e17ee7d4914c8a8f0edc2a388cd031a116444a4547878e24144c643f7806a415c8324251880a101c485408b9136022c496894e8117226c04584371369022e04588a707ee226c1288241003224b44ad854702360c940a68757016241542db8f63231e13ba2a3c981069225aa045c8a707d609442a3808b1176222c21b82411dd217ec2fa801100461b1479e83cd12220c340c289af11a6059c74b408b914e094400f81c50bea17b4120823f1dd23b6c45d80ad059638743358059005e022c24385430ee23cf41b990851e2922ee2fa85ed130219b479a86d71e4522ce14682a31ef1229e11f824105162554834489b886221c2445c5f50bda4f64a2780b10cd521c64a189048a8f50e4128c547003e094445d88ff111621c445991bf085e10c444d86a9208e15b4453489b882a007c12082431b1e1abc191889a90e31d5420a8243048a3654957425184a2007c3088871086e226a438c01f113e0cf445d482b8eae4a3a00fc01f1f7606323b6c5ad1e1a13f43b6401f825a20ac00f85468607107c6ae401f825a004400f8939031a090c11f841f0d3a0c0a415c82b10e22412415c82b120a10cc4a1482b886223fc096882b082a17ec2fa90010b361b142794e6b848a08fc8994e67a8f20d341a1898c9caf15fc82a48d9878e0ef446c4547925a151a727c437076939362d281711efd23fe10488fe9c97004400f8939925a03ea488c9110d5e24e2722c6af2069390e21c93289c5f16944b24d8f848609146c783fe9bcf141c47b4d91879a40a26c6c2410486256c93e85469af71f947e68fc913c50bb617682eb1c9534661748d8c93ef101c6f349e3a29a4e2495949278b46168449349cd8b5a168c21f8da10fca033c7e6822901fa05224e0c56906e926f62ba8fa092a70904121843b12a526ee20184051311269e2d5874c93230354108497b8ade283a4bbd44f27b224144c880b10cd2151e4bb8547112a0d2445d4977913e27dc1a5898c92b7253c4c289b5069227324a7c94f131a0cf44d3494f865e0ccc4fb4905886200441218019048a105430883ff00a6253c3438d350e8a51644ad89bb120a11144bb83d707b202ea4bbc019014a050c029868709b612ec7424905803202940678209048208fc99382cb120a24f44bb897b12d616b42b685a50b92406c79449bb8bea17b433691c507ae02c4a27495b8486091420a83ff00a61a1c3a285ed0bfe1c1a4aac5f50bda19b24a9c1170641253e0088019003e081c07d80a49287090c122841128a6521c1ff492d8d4e247e20f945291ff10d447f49178ade532247fc415200121c6208873b8d3e514a2b9cec526e23b8c1478ed08a8f0d1c1a989a688b302b4a2743758b620664719436b810e15ca138c40b27b50636122823f06d60dd437d818d08360e420c6c18d13121164138836b031a26241198245128640fc22cc331135d063622c837506d609c40c6812d0022008c11f801f06d21cec059887101f618441f5818b0a8d21c672583711c9d1cee096801906d609041228459002202dc4388375122e418c0d9873b086e23fa39dc23f0df638bc096882b0e76247c080894f12b615644aa491f937627042ac89bc922f11640968011003202dc11f836b06ea09041228871025a42f4415873b0e0226f408089548e7739a41b88e6488b309c41b5944e86eb0dac138818d08b21cec2188439086e0dd22a3c011003e087c07d4375825a20ac1f585470bda090400880190bfe007c3838917289e02dc0bf80fb1c9a0dd47214917848208fc1638487025a20ac14585fb0bea09049ec866909821b1448b83751ce63d3473549179cce04e476f4547825a20ac0088245047e007c1c792bf01f6392c7278e431c8a0dbc2a3473b88b2063409685ed0022090c2ff801f0c2203ec68c91648c23081c121824508420ffa22cc36b031a04b400882430032091411f801f1cae364477b8ed701f609444f1861107fe086c749836f08b22622308c2411dca10e421b882b06ea39d22a3c943020226ba1bad45d061626d21b5c12d0022007c0c68271079a0f441ea836b01f6008c920436ba01a08fc72585ed0022008c2ff81851c8a0dac22c83750e0e395a22cc34713a10dae4c488cd02ce242a138c271210e25aa138c343031a09c468c83310bea17b42ff824512de10dc2cc841528ed09c60968011003e03ec210812d0022007c07d8343040e0cc42fa85ed0bfe09144b784370b31094610390a4831b033c84b818d201a41da0c6c251031a08fc13883d105d23b1a138c27104a20354067900d290909c612880d5212e033c13893c7201a0daa138c0cf20ee405ca3b4251831a425c4b58251079a0f444c4898d080609c42a38233127e1164120824327a1151e84b896b04a20f44a2d898c84e304b421b945c84a306340968271130a094421c893f10560404734425184e22614120818d1dba08fc7638d7b212e25ac12283ad0756400412887b120563f6c42590ff1dd6151c308833f134d184624386c70cd2254c7784251806a) (q (ReplayFast.packedGroup 6 0x4be09e8f2c81b3477424382af24321dc4835805522c1028674a82731cee04e478980a11dce00d41b78ed8814344ac70d8135005a0154050836f00963b6472c82a105d2030c06c8109060e35b415d8ef904da35643d9921881b3030c01687830f0a1df4815877501b209340b3812e82733c841398e7700c2186474a8139088618f431a81d503f23b9c01a89dd1db107e630c860c83ab3a541398e7700c204e431a84430c7a386c0a6802d092a204477381d50b9e3be4155826d238e0c3451c87730bba07dc81581f88b9f0aec8dd41f99b2618820eac273029a386c73b81391d2a364c79681d50b9e28e476c81f900a235d231ac46f1b26121c26384c31c363cb4016881103aa3b9c04687730ee240ac835847508e6177428a862180ee0e848ea8ef91db20a7c8d1444384e6110a306c2bd23610c3624a894a84e73a54139807100d201d40398eb11c363c4c77380351db200b414a8d210c1909ce1398ed9061a1836a508f2c8a93152477c430d84e63b641b7830d1e250dbe25c91dc861b09cc76c830d1c36364c8ea8ee7052a3a540ea802d00b2126487c430d898e4772139cf211d2a00d477380390c3209cc79684c32222386c150814126aa0aec77c826d06de44b40258e5905d209343da87b90efe1ddc83342739d2a00d47738273061a173c70d82bd008a02e22e7c55500fa0a840a084ab03aa29d451c82bb04010c362aa8e9504e600e424384c70972386c78982a10282075402d89ef23da39043b98f3b1e6e40ac765831d0db60aec2e78ef9146629041998d5884e704b48888e1b029e0a8402584d901423cdc789860d05d62422136c1d903a63cb487e8e9483d33cb4871805f8e523cfa01ac0351e2609cc70d805f1e0e44ac7998f210dae18d473b84e91e760c340f4812d0286188472c41e980be3c1c1398e1b006a3c4c31a8e7709d23cec790912b1e66011425d806f048e09b468981e909523cb231ac2731c3600d4789805f1e0e44ac7998f210dae0a341858d3f11c604e43e08e590f9a13641aa853385d63cda02fcf2100be39dc01a8f1319e2017c73b82731c3600d4789828d0c6a1b3c2998d051cb200fc0a18f5f1e6613046e0453380be39dc01a8f1304e6386c6c9849f093a3ccc79691370a66452a6a1c4e91e2533c62748f3a80bf017c09c8f2080bf09cc70d8cf11cb200fc02f830b006a3c4c037828d1e42326c79986410982350c6a581930f621ed43c087cd123a0d5406086c70daa3cdc1218615238a191c1b380269a9700d478982731c36130432082eb26b23cda6a1c0351e2609cc70d84c100de190407e86dc99e3184c14687bf85d204c406183f684e709cc7838613051a3c840a08d5684e7016401a8f13051a09cc79987bf21da34fc79d891589d239da3dfc02f0f7e40ac2a1c7211b0614f672c84d91e6d09ce0178059051a14f42a18e77061633d43b9877120563f6c6c182731e6e177426c91a71cb1150e01a8f1309d23c8448a8f3a8a7b00d478984b90c32190402c828d0a8639dc2748f211e76050425590ed1e5a1f0c6a1853d0eee3a546b28eb08a87150c79684ab1e41150e09a80351e2612e430c8641005e0a346a1853d1d2a3ac46b281c70ee6150c8158f3b221e360c36d8f3686e312847904035806a0dc470d84951e410dc601a83710fe33c1c2448f2086e300d424390d506e100d63f880351c351fc6790802f0eb7050440843719e6618241b8875b1c3600bc8788f208eb70dc401ac0351e410dc679984931e410b1639b8f3e806b0a3401a8cf11e65093e3ad8d78806b0a348ca8e7700d200d472c837302861ec43f88d4b1e0e131c26c8f651e6e0b143068d8305d63be401c824f1d2a0dc48e98f3e806b0a347a68f3b1a0a3c1c26390f5006a18f46c191cf1e6e3cfc36d91c49a031b5c6804dc19b8239447894c3d8a9e145461e4e51851a43da6e0c28d04da01bc7b380b7058a3be46e083b09c7f40746a54dc1a1ae078c796911b1d2907a6037824704da44ac25d8f33017202dc3048865059207a40318eb0922b050448a8db7a12626026d6c6cd0c56050425682ef00ae363e1d08eb08d131ca477c46778cee1b2c31586070d1244c4a4c87fc8d1319dc3fa88530d1135fe3968f2c827b1cb477c4113827a044c72c80131d2935ee26184c91e0e386c305803100b635760a0934a9a4b10843a240058062054400280db0ee60242680c2a31a0133f632d80890ae238fa0b9c437262e05ca5ddd1a520363c6a4f4c9b91a3905ce21b82d706420a0c20f817301be082c9884173883e10dc16b9179207605ca4e5c3bd0e75072e20387e50fce3f343cf8fb5039608524ddc6a9204526be34d9470927f10dc49f48af880622ba455c5a5115526ae0b889ca933708246d6498987e63e8a4c2c05922a5260602c8d7e80d7010403549778c22349246bc43111ad1fce26487f292b70ae48a1494f8926527a12ac61304a91a4e3498db6928710dca03493fa70226aa49cc26d1ca1247e20c89e88d1f262c347435f87f60d7a152c2a519f9232630a88c884bb0f6c12e46f986ca1be2488c4f90aee228a485c5bb2721234e741924a919b485c3f2488b85ae370239dcbbb0b91151e20f873a8487151c121891e85f30ef46d042438a8e233417c868700a6090c122869d111523362a38243047e0bec20f85469117022c1ff4547920a) (ReplayFast.packedGroup 6 0xd477382410026340472c413582123b64790802f29523c4a084c12f0056386c01681091e7e225c1c691f51f7602cc0c44109825e00ac70d84c5054d00be0158e1b225612ec0978f32805700ac799802f1db204241b78f12821300b40158f33005e3b648e48ef91b26013c0848eb11aea3b9c14c90fd1e5a076411f8499026a39dc0098e59240e3e343b84135805e3b640158f331b2600b402781091d6235d477390fd1e5a12648e48ef9053207646b78135241a1f0a084c02d00563ccc87e8f2d005e3b648e48ef903b201f40c881ff02123c4c2a78515108e3b9c15b82ab15ed0426016802b1e6643f40178ed923923cb477c84b923a603663958f3e805f00b40158f330c32013c01791cd1e2500be150802d00563ccc87e8f2d0932016c237802f01b23ac428a81cf292d036601a8ee7048200b40158f3321fa3cb424c805b005e01f40278157074201dc77c80271b3603043b987710eea1df48158781101a3c8406c8e7715e20c3408485010bba0ccc83240d98482004c72c8e05239500ae0158ee703aa3c4c097848700fa00b42338f2101b23b6409d829100e601dc77c8e7715e23ac44a79079244503660158ee703aa3c4c36b88fc805704bc0158775101a121c79086d7293500ae015805f806a3b62015c02b053a04bc243802d0c4e0e1c4c28e591b523c840e29214805704bc2438ef90ca201f401682531cb2017c015812f090e0754789805b1b2e3b6409d807300ee39dc75881cd01b1094e0978487005a094c0ea826c84a7194403e8ef900bf3b9c16782531db247d402f426d9e263be4136813b00ee0bd2136cf131df209b479d862f0562194403e8ed905a200bc7658e77061a3c8209dc2af03aa3c4c3178241025e121c016862705223be41598e59005604ec83e42b39e260acc17aceb1039a0abc317812f090e13647908f3710c627ba159c02d009e055c01382b31e5a079c17a42b380fa04bc328855509a509b6157826c85230acc3e2426d80b63c845998d490c0614f20eac12f1e42075479d86cb0c5612dc7968487055e050413680930e4e1ddc79f8f41109a197439b86031e6d09b60ec81cf03f3363c77c41d5855e04bc25b8f2d027209b477c812f1e42121c0168d930c4607e40ea8f3683f3050430186d103f20acc76c802f05d6150c6c141f9a3ea35b476c8307005e07e2136c12f096e35fa0eac97909ca1bba097c02d23a63cfc394812f1df2075401691d31e7e1814027829104da00d477382b91c3600bc9368f371b061b4c17585438f6a40ac429884b0d16178432e42f59ae24132136c29103d20ae41368e1a85230a4470d826d006a3b9c12081d5005a474c79f804f225a49b461d85e50bce1c048bf8c2a854f1c9c7964291805a256c0f4c0351dcd0756016828b03aa3be40f48ed905520a4470d895b1dcd07a631387c483ab0a9c097d1dd1db1028614582ad0a9100b60ea8ed90c4e00b483a80a11e6600b479681d51db204bc2268138825f04bc79941398e4e3cfa016c1d51db204e473b80a11d2a386c01681e90a863c4ca3e8e1b1dce016479982af1e42050404787711fb60bd467845439c3607a477380a11e663a54016849b0eb63c82139c727058907a60508f3304e607a479d427384e63cdc0508f3303aa3b6409c8e771d2a3b2c1598ef91a860abc24d862f10c6471a139c1d51db204e473b80a11e6609cc79d8ecb0566125e77c84438e520b161628f4084e7028479981e9855e3a5401681d51db2364c79084ad028247b478991f905663be439694811e59075609c8e7701423ccc74a803903aa09cc79b81e9109640ac39084d91cb107a679984431c363ccc151826d09d207a2139ce1b006a3b9c79982a30072091c3698d830f7240ac3bb884b04da52ac495862b1d624dac79d426d895a3c820eacf330c1207543da902b10a6212c1368f370da60bac13984439e2652a479042739e6e13a48908f3a84db0a8c304861f1e4235e42a88f1283ab0a8c2a1413981423ccc09c8ed90c120a8c0ea826d1c3612ec7898f21129e43bc6bc426d83aa121c09c8ed901423ccc02a81351b2e09cc29e41e99e7618ac36694aa83ab04e476c80351dce028479982a31d2a00e40ea8307061e3cec1368f370da6360c815884b03d2386c09a827283d30284799908b1df207a4789918900bd07a631794ab092e07a2139c0a11e6604e476c82a31d2a00e46c187b90eee1b4c01a8ee719ea35946aa84af1d623c4c6a08f2c84db04e476c80a11e660a8c30484d90f7e39620eac1d51c3604d40fc8f3709b23964471824d8dae3c820fcc2a30da6360c1758d9c83ab00d477382a3008a07e472c84d903aa3cdc78986d31b060bac3da91890f9a3cfc1aa812d28e61a220fcc2a30c121efa0eac2a309b23cdc6c187b120d6075209cc0a11e663a5409c8001006600b472c8e1b03f2189c02880fd1b260ad403694a30526437c7898f370c923cec69e826d10ba121c8a841398c4e014407e80a11e66364c09c8e1b049a0ad403694a321be3c4c32480611e7609b424391610e3a1ffc72c8859052634f479b426d856a4e7ca56814a849b04e470d80a11e6607e67738d3f0f86200ca3d8f1303ab253c79041398c4e01440508f331d2a04d406c81d3038e3be475883a11dce34fc3e1877726c6427a06cc2af1b262bcc77391dd01b23c4c8fc84b70566))) (q (ReplayFast.packedGroup 6 0x1648c68f1280b300ac3f8402f80063b9c0158f07005e3be402c848f094a3c4c79680351db2186c9a2405980063b9c14a802f1df200ac78380031dce016c03b8e95011a3b64160806100b224c43058072811b0164309828f126101de0178ef900063b9c8e4805e80e73d1479b406180063b9c14a8f3b00b600bc77c80031dce01640168ed923923a546db915c80b7000c773805f00b63ac40178ef900063b9c02c802b1e0e00c48e482c11d2a071c14a80910ee61dc480e8fdb129a260479f8f3b107e3d1472c8ead1e6d016e0178ef91e5a000c77390d71e26016c0168ed90c360b0414a89811e7618f47a286711e6e35ec790405b9e5a435c789800320e63b9a017c0031dce01640158f0700620a64030805b0f861ddc4018d9f01223cb40e68eb121ae00ba030c02b06e23c1a02dc0031dce00ac783803100c239dc02d8da31d61016e0018ee700b20a640158f070062018403e805b1e262bc404787710f023c8473b802d1db2435c03c8f2d00e63a5449885dd106501ce11f80031dce01340ab802701820c2c48e406180b63c4c0018ee709d2260479d405b80063b9c14c90fe805f4284789402d83d2000e0158f0700060af470d837100563c1c00182bd1c3600c415d8ef9056e3b64145802d0ee640aca5791c3058a3cda016c02d1d2a00ac7838003057a386c01882bb1df20adc76c828b048233d4a4e8e771d62004c6828e58805b00ac7838003057a386c15d8ef9056e3b64790806109420a92002c07b21c1000e01680031c3600ac78380051d2a00ec6c98f210942018402d8ef9054a3b64155807700e63b2c44290e11e7600bc02491ed029e3c4c51784bd040101de790800300c2016c77c8e1b0556001474a802b1e0e12841528ed90c3600b46c98e77029a015453a8a2f040207dc25e8d751e26492402486c70eba3962030cf210282386a02dc0031c360e84758805700563c1c250802d000a3a5401d808d0ee640744a68f3f2206016c72c883f04ea3b6202dc02b1e0e35442938ed91e6e1a74132402d8006386c0028e9503a6071c0fc400380563c1c0028e950076364c8af8ed9005a000c73b8e591e4204cc0158f070186184c174934f02960fdc3bf829f0fea3be46a88399093a3cb2001c02d1cb2364c8af8ed900da4cdc32180051d2a3b2c79d8f2105d200ac783803b027e1b3c0018f13226e130489f811b038a06cc758815300b63cb486c81f51e7e3be428b829f02e9016e24e912e805b00ac7838d9322be3b64309806d266e10dc0028e95007e00b4765831302860c9c7b3919f016a3c4c24384c9034a3cb4758806500c100b673b803f00da4cdc21b80051e42016c0168f1309823d241c2402d9d6201740158f071b26457c76c861300da001474a846f0912018479684c9121e00b405d40618a2a21e2016cd9322be3b640028e950c863be40fd802d0992436479f405b807e00ac7838d9322be3b6403680051d2a0e8477c921b1e26122403081eb00b5018601f802b1e0e02ec264805b9e5a0a7c88d402d80563c1c244829f0f7900161208d93000a148c0168e1b0fe601b402091371e5a4cdc21b851502ae078c03583a7004e177c16e83ff019a086c826402d9e4200ac7838d9300fa00c4250802d1d62015c02d8ed9239225048fa8ef900e63cfc0e68af10c1e0434046405b85423c840168eb100b63be402b802b1e0e12840188d931b66396402380611cee3b2c44283131e760e7c0a091ed04364cb478982e51aa64302030c02b1e0e1284018813700c2023a02dc02b1e0e1284030949c805b3c84321824100563c1c6c98157074201dc7548ef912820c1c1558ed9005a3c4c86b8f2d03b2016c73b80131ad2396202dc02b1e0e12840188055026e36cc0488e590ee2011c3c09141004d00b66c9807712823b641d08ef90556055c0158f071e421284018807d048211bc02d8db30226396473b8af1008e00b404784cd0ee6079c06d400580563c1c00291c91db20e84758812f1c36256c24384c11e2601942398e3f0ff904be790802b1e0e00148e48ed90c2600f41d08eb100ae12841508d5c821b3d6c3b9402d9e4204dc07e802b1e0e128403e812e800b00ac7838ef9005a386c002810d1e422bc425082ab025f053453a410d800a00b470d8ef9110a0aac790802f80563c1c2508141237100160168e1b1df209040158f071b26121c0178f13097a01ec7968f2112820aac0ec8ed9021a34140a08e591a5e004c02387711d6207fc3c58057000a0682086c02b1e0e386c7908af11a5e01863b9901d04e900be0168e1b00b63be46c982ab005e01cc76589411e763b6431984771e4100be77c802d1c360aac2438e1b00b600ac783803115e244d4047402d848201b40209337060e00b471e815700d6121c2608027025a043478980c11cee01848948472805b01b499b8307086e364c8af8ed900823be4120802b1e0e3ac48cb83af06c6009c060802d090e13047908f1300ca00bc73b80c71cb20a7c682402f88e61ffc3c2891c805b0104120806d06c6009c1fc9337086e364c8cf896d24e100ae0158e1b005e3ccc01691111dcd00b6016802f1e6600ac70d84c7025e38f475880351db2472449c8ef8825f00bc799802b1c360426161805e805f042476c802b1c3604bc79084c51e5a121c0178f130c5e00b409a884920d63a644a78eb11cee) (q (ReplayFast.packedGroup 6 0x4408f408d8022048a045c01112e9020600886b880ef00440db407380221a32036c01112e1015e00880de80ab00443d14027802220c2011c011031d007e00886008033009c008c01f00aa0044121801900da0d0c011889e803f0904008823f0bfa007c14585f50bda19b436f8057048601b4172890480db00644da8011065a090a02bc4372701015600f844110e1007e00f80110516015200fc547120a006400f889f131a004419689b50047254c2758946803300441a082428023015c008808b0c210046036805700e60904011823f2482004416382cb28d21b849b44011804601cc92092bf084209040088019048a08fc1e682c9072219a48e989af016d01ce21085ed0bfe3f9c383933480af226c03b808d0102023c02b8933125a094446083c7087e1fac409857b124e345a02bc08f00da01dc046808100ae23640088023030a090c0398407047e10fc3f3879f012227644ef85a30d361bc47944091848601cc11f80a105d21bc4744869b01210286203843f0fce1e7c6d082110b46059c479409182ce23e2047c06d00ee023448c808113e2168c46f82410af616ac4e38d2b0b921c3c4e8883713d60f349848037128d0206040892d01163632040c7510101023603685f50bda090411f83d5059211649b2823f003e24b4725889505da020404686e11ca9023611f869b0de1020611f8edb04860bac34d8f3880ef24b4482818d0852227c217842d128e254c4da406d810201dc496806c810323fc03bc077113625ca03bc93d04860cbc275896e80e70d24121406d92d625cc733832f1122254c4b74061883250e202fc0f10b7e0464694405b8ada4cea02bc01100460f340c38e6a80ab090411f895511663b6a01bcfc91f9a16cc01b8226807b1c3c000403b8b0a415201bd26b1a4d00d621d93ee805f096c6d5402d8e1e498c2b48dfa80570b3c02182c8800701740618e488003000c799802b1e0e000424f8f20800301cc0008e1b00563c1c018802f109a1ddc67a8e77109640740168ee70482017c0018f330c0e3c8426781411cc613a404780931cb23cec02b8dad1d623be40098060805f000c799824d006a3cdc0178f2d005a3b9c03980031e6600ac78391551e76000470d80310c0e364c32e862f1e263c840a08037011e1dcc3ba901d101a139428185c11416110c77c81f31d2a253479f86ef075100de02a8914806b01cc0018f3300563c1c8aa8f3b0002386c30386d30cba18bc7898f2108c62452017c0030056000402f855509a9000679080011e6e00dc77380351db2010c11f80031e6618c4039802b1e0e1b5c6b9802f193639647898e770286031c2b382f700de247c860400180063ccc01b8ee70c6201cc0158f070c0e1b4c32e80811096212473b901d06e63c4c790905900022194678403780e6017c0018f3300563c1c6c9806d006e18a43178f13097e3cb402d803b1e6e19d476c82b521be189409c403b80063ccc02f80370c5e3c4c25f8f2d000609cc799403780063ccc126803700e600ac783800320223cca01bc0031e6600ac7838037007600f472c8e951db20ad48fa82931e7e3cdc03b868880e702340398e1a811b000c1578f3280e7000c7998073011a3cdc0488ee70516000c7998d930086487413782f1055a0e7c77c409180060a5c799408d8516000c799802b1e0e0abc14b82a3055a386c7738ed91df201dc72c8d63106a39dc7658f3a80ef113479f805f00063ccc6c982f306363cec03b8f13097e0a9a03bcf2100063ccc01586771e0d01860e98e9480bf017c70d802b1e0e000c799803100c240746e2406190961dcc0158f0700be386c01880031e66181c157915519ea3cec73b84e9011a3c4a02fc02b1e0e000c799860700be3c4c0308077109602366bc8f2080ef00ac7838077005a3b9c036808d228a3a5403080031e66181c428901d2056253479f80911df207d42268af508ca3b62048c06d00563c1c0018f330c0e364c8298ed91e82010c312826721be0b943248f3b0e6e1b348908f36811b00b4773805f1e26000c799862f00563c1c15a8ed911de3cdc15c849680ef000c799802d1dce3cb403b82b9027901de796805b00c2000c799805f187a45c409e406180063ccc030807385463b62030c28b00be00b4773806d00063ccc0158043055a028477c8f2d089a45c44ad85150a22153c66e405f80be00b47738d331b2614da02fcf2d00be00b477382b91df2000c3968f3280bf3cb402d802d1dce34cc29190e700da09040158f0700063ccc3038d931ada10dc05d80b903661d7c08d8eb10a9a39dc02e850b10f2009c74a896d218d016e0018f3300563c1c01f80410086396474a8ed90a26346202cc36302bd00b60018f33052e00b47898f21005f000c799802b1e0e181c127402d805e00b473b402f80563c1c0018f3319363c82016c0031e6618c40158f070c0e13a479d88650d9a00047ae400380063b9c02f802d00b200bc70d802b1e0e186c02191911e26016c79684c900c23a5403981f5089a02ec3388f3f00d218f44a68e770e363cea039c02f1c36016c79690db00060ec2030c02f1c36016c79690db000647241d8405b80c23a548e4805a80c300bc70d805923223c4c01680031dce00ac78390a10ffa4074230405b9df201648fa80d8805b00b402cc02f1c36000c0848ee6805b121c0168ed90c36) (ReplayFast.packedGroup 6 0x279a1d3c70f074d11364a4929328b2223427e896688870e042d4845308ae14bc80c883b10ea17221f2c45308ae16a429788290f5e4e621c0c27504b6284213ac25b04ea0e0449a89630753108421c911487030ea4291838087531684187438184b611442298d871b0216346be4371902e41b21b7c16b06dd0c8e11a8815103e07e215dc8170469096e867875504b50a862ad828f861e0f94157426592020814187425b851e096c4708265249e2522132c28f085e0dc212dc28f054227b412d891b04060e042d2816908a209944f0855908ae146c40a826788ae11542d787de84b70e04150828f13da09944f08559041e096c412880904ce0aec191425b85420a3c4f685af070209944f0855908ae114c12d852f129206442dc8a12874f0f0c3984371854227b4132837113c10e0614792a113cd0c6e32a872e861f115c22984550b5e1c3c411430d88ae115418d42a1a5420a82185d29311510bd605e86731c2d0bce3aa85d885e31beca3042a18b6a0a842ec42bb851e09944f084fb072e27e2150c2bb0542160414788e113ce09944f0855508a2115c22a875113f213ec4508267040616940b4851b102a1f7c2d9894902320e0215dc2a1051e09944f0855508a2114c9848949250e27e42d98655096227ec40342a18b6a1752147c2a105760a3c2148371250e287a15dc2a10752099482a85550b020e5c18642a1854241542aa82bb07520bd415b85a5040609942c5842920aa0ea422b8455061e16cc50187dd0fca2054440830b0e950aee15090550576155417882f285eb0a8c49742bb84ca415489e82a187520a8482a85550b0224a417a829f0fca280c98482ba85430a3c2b883a9074e0adc150841da6122402150c3a906920d3c19e82a0874f41542c0828f0ae210a41d4845708aa230c10184070b4a4c2415d85b30fba1fac1d343a984ca0ea414786550d8e081c2288fbb0b6e41542cf92c1201a4afc0de815b01ca006420e858b0a1e07cc2f485f10dde1bcc896866b1efa3e6c38f8f9c883b1b1c21e8f63024e0d4c8f843f7a3ae08d21d4cfbb05d226a4960834711790dbe380823485d31d449f8428f84ca0ba4490828f0baa15547dd8993080a081c228845308520a8c500858111ca27f41e3900d257e10fc0b087e7102e08d437d8d2509b214dc77e428f84ca16e42da895114020a3c780836e85d3099482a855505d223942c082a314010e9e1a4843f076e0f1c1de833d119e236c46a8399883e04f21cbc69b0ea24dbc26d873d00963f7a1c6c29d070b14a469343818b6e0dcc6a784ef09021b142f3867f09c211b426d4373841216dc68e81291a9e13bc361903321350dc62b282ae86df23947f389d48577240415d88c686471144229808709650c36186893a863716cc3ef430f8aaa160492782a312b90c3647d82b7142d0c2e2aa845108ae0a8c186858105e20c2c497430d88a2115c47488c30617146438f85ea85eb0bc447442f3854623b2178c5550b020a8c50642ed808a0bae03780b685d3155413282b713f90b560bb8108858b05ac3cc42c18fca4d0a15ec55505450aee15b895684cb099482a42a388520aba132c2a30aaa15fc2c2826508520abc50682b711d90ae638088f6856f114422b82b38b4a05a4a5c8dfe84cb0a8c214857f0aaa0994157895d054a24ba157c45708a60aba158c70f26ba498a157c70f24c616bc9ae42ad88f2152c8ec915b0a12142c36f93bb014211ac04742ab8fa24f3a153d2671a350a8e950826512920a8c48d82a5887225da151c20313ce1694132894908ae11541198e57136e27b48db85af24710a8648689132786241a13ac5b3085e341c2ae8274853f0f1c2f5429d840a115c22a85970f5e089a14cc273052303f411487ad11024ddc8f1428f8b623aec2b482758f56406412d427388f23e0a132c26520a909b613681f884cb15542bf858504ca23b4137c5b108ae114c387826d0a59099e45092c1123509962bf8267102e09942aa85b104b609b680c887d25d5099650682650b4a24bc13689ed084250e4456826f0ea23eec50f8349133909be9f083471339099e2bf855510f61ea43f3882104ce164412d8a0d0b4a24bc103826d13da109c1e3822926864acc99589d7061e10144e18fed133909b622887551a6a405c26c8f0884cf15fc2d988210aaa081422b845504b6283440582658aaa114422b851b02c205a495f892e84b7115c22981990a5d096604283bf03c1094e207909c846b147c2c98520811b023411a42518df61cd2127c35d24de0e5c1e69200849b10dc13c832311760fe41db903e848b3f347e485fa84870d741c0424188aa115c3e8423f84760b9c16a421b886e4b2a0fcc5930b2207a6387852c83c7497c10841d98d22007a0eac0752081074e2dc810d0461073e2188d23259e09e41fc870923320c8a0e6c0f126dd06de2098ebe83531a7414d928e834b3fd465c418f8b6e13b2033c0671a8a42820c6c4fd25e906160a191fe802300444f440138022004a0bac0111b4d057e008864682af0044322413d80221fe209dc01104b103a600880e881c3004407041398022107209ac011123d04ce008868e825f00448bf4123802241c208fc0111389044e008864a821b00444dc4109802206a206fc0111361036e008899e81b300444ca40c18022263a050c011131502460088986811f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aea133c753100105260568148817f160c8ee4075851e099c05f85ab00ea168c22b84552626080c39187a910f60e34696845b07ed0a3e15b8075017e168c22b8455262620e493c88ed051e10bc21688c7055e347446a428f856e01d405f85a308ae115410185ab0e4615dc4729313107249e414788ec856f02fc2d580750b46115c22a82030af61c8a133c0bf0b5601d42d1845708aa080c39182b704ce15ec47042b7856e099c05f85ab00ea168c22b84552626080c39187a910f625249598323229a1aa488f89ec856f2ad405f85ab00ea168c22b8455262620e42e582030e4621ec13388a109f2278472e89b7085a09d41854267817e16ac03a85a308ae115498982030e461f9c43d84070852524c392843e84b70e247df40bf80ea096c05f89f304ce23d45088575056d114616e810c861f16fc08c84f284cf096c05f89f304ce16cc2d789631436506480188b50676272215ec3bd1b420a76067936e84cf099c1db825b017e27cc14e807484cf096c05f89f300ea099c4be83c5053b0a74150c7e50bd50a7612d80750406115c22a82a084cf096c03a826713920c3c45a80ad057a258c14e807504b602fc4f984290406115c22a87dd0b2e22043d78dbf0e990af612d80bf13e606ac21c930103fe0af450d430f84b602fc19d89f285431f7c14ec5a51421099e12d80bf13e601d4203843704f20a7445a825f13b6099c1de8963270a4fb43548e78853b096c133809912c5099e13c825b017e27cc03a8407207e22ec1ae82a0817f096c508825b00ea114422b85a5017e23d40b48267116a097c4ed91a10f42206414e426780ea096c05f88f502d21694228845704ce205414ec5750a35099e12d829d1526258a05fc0750b4a096c10180bf12c634b450d855b061d02fe12d80750b4a099c3ce91a113b60f6495489c90406115c22a85b30fba220405f92b50ea6289a133c25b00ea080c14e896304ce34b450d41098a1237b203ac25b00ea24d40848a110aea156c47a8a1b257e114c0bb81b088a701d412d8109142215c4502855b143615d447a89350aaa403495f8fe702ee113404f847f0a9e1c5412d80751422276c38081090ae2281449a84210aaa1144229849109a23e2420e8706861b081c2dd8f6d13fe167c08781150a16006214ec2050619004e21a85bd00261492137c0a72326027400c407580ea04242b68928848302043724075821201d4137415782ae153a03ac109071a042403a85c30482114c95f900d02ee113423f8f0a84831144229804f257e403477e81770906113203ac109053a013c2288453257e40340de817704824c0c063801900ea3bf2120c5ab07ee0814120846190f61ea422dd2b304ca453214ec109084215542288453201a3f9c23c829d07ee3e5c28484911df90a762d58205085e0a74120819110f644742a74381883a19b2027c421009e4bcc1c0821c836306c422d409f813e116e226900c88b3081c2cf850b0a12108423c84810906022c979844d043a138c0bf861d0e0d113607280f50031107630b86151a4909be2bd826e87ef15b44ab438d8ac20e32191c45708aa081491c8322871b15b45064323885e0e32185c9ed0aae279a147c87b04eb1d3435491e284df15b447442658d52447a084c26504ea042413785ab07ed09d6185810904de0c8c1178275118e255c2d085ab08a2115c7ba828f107205840b58817128a146437d8a0684eb4a4ca2c82751f7616844cc8a17069622a2191c1090b5609bc210832302c21134147943911523eec20e404f809e474c9368d24889b0c8c0b081090b560a3c4f34323a57e09ba185c26f021216ac185933f051d0c2e137826502120c8c2d583f713ce4afc80681bd061608bc4ab430b84de05dc084945901ca285c00c830b0b7613f4241845b0b9910761a389988647042413792bf0b5605841478fbb13320d1c191428f88a2115c14743f788a2115c95f8161051e2832084c26f04ca042203bc5bd00ed042612d8a1b07ee042447a83c7078627cc91789da8213096c96088b504be284422892bf201a06f40b0817701ca006420e8235102a16ec08484831e96258a20ec25b13b61c0450843f78842088412d930912c610744f98a11085e03c445a825f257e276c0b083f6883b096c103841d11ea4afc7f3844d1dde0f740f78fbb12fa48b4746444d88a607cc29b8eea883b4afc12d930912c60584508825b08a2107494988b504be0dbc4ed441d84b6205440e8fcd0f36078494988b51bb602144e492c912f90fde228837087031364692437188061c041fb843e86474b04454422f8b7a149421a900d257e004e009823080ef04641178d29037a037403b42af837e06cc463427588ae115410285ad0e4509be12d8935055e096c49a85ab08ae11541c08265083a24ba132c26f04ca24047f0827484cb09bc191822504c90c8e137825b126a0abe2d0892885430ef44ed426f84ea3f9c95f816104de0a82147c5a106e2146a137c28f055e09bc2d0842d08990a8612d845108a628444ed870106460a821f2d2bf201a06f41f2444d92ae037c4df43e581ca0b5213ac27504b623d414785a111d1044608892fe8703081439142a38872372a13ac381033209d41f282a303222524221c4390f6d0f960cc8191280a255a1c0c275070224a41f2844308a6115c2d4852f203220ec2e6844d036e) (ReplayFast.packedGroup 6 0x7a1f2c41f0d363ffc06784570d7e152446293c316c90cae2bd866e84c7177c0d4852104c62e642d5832b18d6512497c432b8b461a6c22b84db17e610bca24933b208e03f408086a909e613c4649859b06060b5c9e1843723f20caa131c1a90d3610847dd852f07ca2fcc217933509c21afc26d80f50c46098c27c8ccb19a251242d092ed138e4cec0c8870901fa04dc972875f09e230d49188551222612dc70f4263885e3344a2485a125da271c99d81910e1203f4972875f04c514be1f2852e8a4306a459585ab0be231ac29083091731148621085df266a1bec595857b0d3616ac26d845f257e058466885a10a4245a44bd45f18b562cac2ef81a90d3a3eec5cc85a30af634ac2e48cb1107220ec3cf879719a205a44559325019e437461a45eda18e00622efc5df035217b466c93eb0be117fe7ba8cea8bfb0a1481c45ed835213f42f64513a786144a2c6c58d0351038e95f817d01c640322fdc56d18f117d60d0878f001114be5f985ad0a5e324a2f8c347190117b63ab8f228bc71c040b58d988bc327dc67445dfa1d206a20efc085077e077a2e1c3632481165e07b8c1e8b23165c2c843d787ae170a289c513186a0d4466c45dd97320cec5c145d38ba6305c1a58c488ba70d441a18c80896712cc5d745cf8b9e308c1a88ca88b9f0cfc19b8c488b87315419d8c6a8b2f0d1c1a58cd88b2331ac1a98c808b1b163464983531951163619d833f19b1159e20582168ab316142ea454d8b3e1bdc28745499e622efa2a3c66504de4c6a131ccb118d6098c61a4543889a405a29ec7cf09c914be7868fcd106e3dd466845278cae0f0439a451f8856040499d85178ada33aa28acda522124bf2289c353069a3122288c46709b508fe12b8fbe80eb01d411f400380ea000a281c0750ec1002603a800889d701d43ac44e580ea178a26ac075108913463cf87e7053d133632a87328983059c0b48cbc89670d2c5ba44b194061e7224cc45f0a31125e20c81d288ff0cec65444778aa20a6a239c6a9270911b62d5830888c716ac2e588390f3e11b444c846288db33148d28bae88c72e0c8d28c8888ab115427e8c8088ab315444c8c80827f2314098813f0f0d114e2b78ca087af0d1ca0e43098af64be217cc97b19d50b5632b92ad07821f6210fc7891cde235a0e9c221043e011c21c81d3018e448a071c0e305a90b06218828f87a23a720d4c1a905f2299c2d58ac1058206a42d58ac105f2299c1528a53051e2ab42148de915750a3e0d482f914ce112c2d58ac083530be453381a915820a3c1528a52851f0be453381a91582112c556828f15860cf4184428f85f2299c0d48ac1051e0b069278a3c851f06a4560875105f2299c2258aad080e16e414f83c70fd24e143b386a90d36174c39e86e30aaa1bec49b41a9851e06a47dd8a8883530b0455681a908a50b0614782f9036e299a0d4c28f05f2299c1eb82c1155a10a47f58455152e3f8451e84631cfa0f1c2018d171c6a2a8c41d870903521e5c21c835d00fa077c19a819114f20f341d74463947a39f4224c3c70e750f5e544828f05822ab417c8a67065e0c22160c2f914ce1d4c760428f87ae0b042e0875708c62a2417c8a670b7e0f5c5618a530892102c551828f106e0d7c7e4899b1ad62a5a231ca53081a11268df8a5305f2299c22485c91fc239f2224c8390f3e3f8451e8d1b15750f5e1608a530ea62ab423183d708922a22231c429080e0be4533883710863f243f6927f087e0a7c9a18709076e28f44fa8aa288af1a742df82091ffa4dbc26d86ef0c4603dc0508133225a11ec8b643d785f2299c810832f152d0b069f083d7155a2a24160845386922b0a160c3d7155a10a4830869b08362a8c1608fc90dce1d321ebca8928b22b0c17c8a6706660c261198a96851f4f843aa828e85f30be454b845307ae2a8c17c8a97048a1f94184934315590c261eb8aa305f22a5c122879d085e081422b8ac306724ad43578a7910f6220481a87ad0322453418484631f76294a231c40b0f8e0d5c21883d1075e0eac32687190dda3ff222bc69d0ea64a3c2318a5287af0be454b83d708a72a24199832f1586516455643d785f22a5c12288370b6611245618339067a1abc53c8aad206a06441eb835d086248143c48d5b04fe44e2224c0eb051f0a3c56042f985f22a24236844915460be4544840926662ab41a08a7904f20ef445d42f99b7a0be2134c625278609a2224c2f908e62a242298ac306922ab4219845708922b02229c47315120be42108453155a0d042328a7888e736d417c446d95860d241a28aad259229e2232c35d079a40fa17cc465155a11b455182f915120d0453c82c1071b3f347e4827913c50be62368aa308ca2ab4529842f083e0e3456180eb0d3a3ffc56080cf0b460be21c6c465071a2ab2236ca5308ca2ab4203841b08da2a241a48341158629e499a87030e0a0204126446d883611945568a53085e4f0c53c834f158603ac34e8fff1582033c2d194b688cb294c1fb8aa3259229e49268753158611941a28a8888d7374ca00446588660b5c80a879d08c7468455d44498eaa112222bcfe71cfa0abc22ac5a11575114e3a983cb1d6d0abe21792ed055e271a1fbc3cb0ff50e361a7834914f24f0c5444389848e0dea191c3f520610c2e3d4887b1a4e0ade9cc82af8e1206443c4428f9eea)) (q (ReplayFast.packedGroup 6 0x1ede9fe80691ed91ed653e8a6f23be1ec63578eec8ecb1abc85146318e2a4f8a292c41d0cd50fce0558469099d04e633f863d0ec901ae013806b0ba501c614287b080d7009c31880270ea61e8c3dc8597004e01c409c806908f216ec2088d2d0152160c84490b120a213b417d92611a8e0f64803854f07e601ac39b839282731ee403880690f4602d4984800c80e31e8c3dc87b5004e165c243847901fa513406387b70272008403884c31d4101c6a2690c50a4a01c430c91268f6f11e42c184d30f6e431209cd44d0a461eec27e8c2715f63eec07b857b16d204e42d1942f17851eee78588551dbd1ed62dd87b48f733db42cb47b78c3241bc8f145978d4e165a3dacd6d1d9613b23d9d0b3257d1e8e01387a308224d6a3d8c71707611be683d83b08db31b647fc42db87f20b6c1d78715003d0e5628486f88373095c1ca40598372016237cc7150df1186e167861b058d1e8e1e880268a4b1494a2680c70272012c862478795b615bc5d542979e4a0a5c770404385ae4a4405c804323591b4e2b78ce08d9b1b247d686cd1f611b2636486d31f5d1a6610587ba8c872c4c2b58b108c0349b426e45c7976a22645e14071a16201c432144af82d615bc30085c6894712bc2518e2c827f168c68d856f28d5009e01393e0827b15b466a4027827a009c7a9829b027e434c34e936f1ffa136c07b80e702ea3f7a09fcf53027e009ca1387870d3104fe013813f0f4637423d7c4171fdd1e8e09f813d804e105c09e8f528e4f1c84048413f8e4e04fc01393e10f0f1a7c14d8ffd21c6136a09fc13f004e3ff438187050b7604cc3c2c0a1090213b234ccd891ffa1c1438185bb08ae0a6c05083e523c6470209fcf531e5e04fc2b68a95067a2afa338c4171b710b0e1a9833b069a309a09fc027082e04fc161813d9a2204f2161c5c1027e009c3ab8dd0827f4c2416185a3027e009c20b833b17b60d345da835d079a095c6ad838f0df605847db87a10f3e206441c8d990b2b16547ba42c38f0a009c2dd87270d3e1e1c16b86bf0d32478c2768ed524163efc240867105860a6a3c3cffd26de1c1438180a10c711e1622b8fbb04660d4c3c1c33b170d1dee2b6873a89d713ac3bd477f8b4604fa3becbf117c646845a647778b4616845cb477382e225923b8ccc9172a4684656461b8c3619aa01ac2d700691d8619d8ca48d7338dc0228f8a804f1c9c2dd869f0ec21dc423c91e31eda1afc35b86bb083e4dbc7fe84db2162124401380710d711dc6393869f0b2f165c7fe8fdf09b51d8622b87268ebb3f347e4875ba29a4174959475997f215bc572473d8e02292a396ca4d23422a72395c72b0e5a1234912472d9e1e129c708472b9dfa3c0c24d8e0e8e4f3d4c9f0472184164c7238ecf531e451c6e576856f18091a3e34780e700311bde42b8a511476059c55046f1884e4b72373c33b06a62c62371c35306762f8236dc56d192107060e081b900311b461e781fc8d9715b42bd8a3a8d8b0d741da468f8d1e0062361c7170e2a33ca35cc5090aa51a4e2b68ca48a97023c285914b0a95023621d808c8d1f257c066468d80820872345c7091c691a260d9875e8cef1424868467590861fb496e466f8d3a3ffa336c36327dd192e8b7919a8c934b6c6fa8d248c8f0eec2b7873a8c8b15b45f846438906153a31ac583003205d4963463388aa098c2e9c43123e5118e2b68ca088ab06a413187550ea611546778463069631fa259c7091f891156231826302b206a422a87530966174c64085ab0a2e4be22e9c41507a610c42d184fd0b56226497a85cb18aa20dc41d90090ece3f845e7903106ba174a259c753096511560d4815904c61d4c23184b30b4618cc6408b0708aa13f43f78c6106a2455c60b46338c6613f47408dd68c6716ac97a446384c6118c318d22f0c570b5c80583d123f9118e13187550ea606a40ac846319de0cfc6534463a8be1d4c917862b08c613f45a088bf198918ae5d78b8315ae1896468862189fa4114a3346178856040402d44638b46118c5a0889916290e5636c925d0729184612b8ff905fe1cdc6f945d398c231e460b83c10ada4ac22e7c36511d5056613181590ea64fc20acc159035218442e941598c22098c0de92bf040e10540d485cf0866402c16b894307fe056404846118582098a306c0170016062a305c6cd0e69182613f80368c0b01341354603803a05648f54601a08609622cdd031106d16467b49361167d16367b48f168a2709e41ea93e288ff0d741428e4e84d30f7c818426384c64a1c289858d04d2302413181a914061f949a18cc50836166c5d7847f0bd60edc09e85908be315c42efc7010e69166e7dd85908b1b06a41a985128a93064413c83b489ab1354424451384d22fcc2c681a90a261642242c017090909a6119858c84c7177c34d82630352097c66b84e109b6012c2f88c070a92166c7fe8269060517c62ef826319ae408422b8ca7065e31fa2eec79f0fce4d0a2cdc34718fd15260d4833b194d14be1dd857502d60dc21f2c6ef01b10f5e7b48a2484c706a42ef826307ca0f5c34d86c1068e0d348c38c170cd219840978c61122231ca1ebc1a907ca0f5a23bc69b1a4a4fc4210820709c216fc26d86ef0c460284248847722d90f962ef826303523eec297834d07c914be7dd869b09c2115c067833b0bba23145ee45218d26) (q (ReplayFast.packedGroup 6 0x2be2488c295082a48a41998345184923d69498295852a19c45fa8b2d122223d45cd841b17ea2cb43ab846519a6496c0b48efb1d2e0e2c3a0491186ba106c338820711c610dc883933119ae1d5c96d87b504461c5c142838b2071238e33888f4852b19c447188f3052923d61998c94852b2cb46598b9b02ce1d5c14a48f388420c3411148e397ea2cb49988cd68d4b0b9c3ed46718ce2004433888e31906302c35284650682312a352c8e3198e4b045d886a5268519c64718671195523be2dd87208d4b1f9c3cf86a491c723bc00888ef06924b045bb8bd111c623cc63148e3884e238c58483bb11e9238e45388e2921f241c486c1190b7e13cc03584ee8023045c68485bf1a3a13cc0dd81b509de03848c790c709ba11a400848fd82ce092447e8e8a92132d547148bac920f106c6e744cd8aca1332482c15302de000a480c0fd11ff16ec39088fb8b76408c277806b090623ea2fac1650be923f69168ec6847b0ef411e48fb81c21382416c3c713810c36078830d105923e6350812e91ef15747d048f593ee31ea479c46511c523be1a4833d18ad01362109295009919c619e832f190508fe1e7823f04ae19c416ccd6705b205e2476c3cf06ba06cc69188e6919b233421f4605815a0f5413c931b03ee0b1c332860491d7043c0bc48e9840a3f243ed8d270e1628a2473c34116cd236e1e788da91cb045400c48e3869e0d2460c48a787aa229c1fc903e86470fe419148e199ae237e919926713551cce1db873291b70d7495548d9868230ba0bcc1790302006246bc3d5275d1b6612b83db0db123565ef8ca319160ef48d088cf9ff621aa463c5070ab60ae211ec3c5185d08ee11d823d0fb5231667491a11985230e1a28c368ec71d8c00448c18a72143a45fd2eb0e1e159443e8767063522f61e6839083ab075427948b595920ee45674245848a1e72454d1b7115103a620c8f6102f603a411042ab8a0e0aaa43fcdc724fd184638785af236e209c94541b98c2221fc0dc48b3a6860d04592846515f522b61a48353146122a69cc914d02a604142fa48a1a4c6056244fc27f00d912967c78fa5094a38ea336c2d7086e19b244dcad1165205c458d46e791362c3c3738a3291370cf419f8a36911b22346af476f8b261dba44bc5a31091094632886e104a1225643e90191fe122463ce881f1fe122360b39352910b1afc49f410d8d52086a046c10d011921e62d48f4e90eb2f4c1a08bc290e30e848f84865879a4812431cbe106922f1242cc33d16f10f5e2e083d6898313045c7816b174d215e380938c902b0b7440a485586ba0f3412b838f269a356a429c3f907de0e4a228c4511b7509563ab8a248327064c12c825490a310c44a193ca909b0f84931468d822e1a321d2c3a500791a3621c822d022206d4074886d0d1a05123d9c1bd0f65026e08a809a90970b5c4d08398909310bc7cf48478ad2211638782e0907f10ac7cf483589ee17320e5c1d10fc9072620385a30b5a109c0e585c90e76072497642df9f923f344f1921705be4b7a419c40508062a020e7c3d1039d20c62d58429089120a6058814e8137026c0a648258e424902411c16d02c6000a410c6bd26f50b3613c82cc902b10dc84e439ba1ca1f62128c2511a49093e1a08c30823f081c210843706ba0ffc16e9107050a0a0c097806d0736047c34a824e83af20dc0e8cfc925661aa47e6911f2299072e20381d703964cac3ce81d11ca5075e7db84070396075c9954811869e2d62405cb6f16be0d145ce4807880a2d1a16fcfc91f9a10dc80a8d2713c60b7c384828500da0424039812e9007046c9d645f387be3bec2f983bf21911ffe0f0807d02991ff603e910a8ff3046c8254173823605ca34cd2bf0826081c21882530d3249022e2c5c515a91fd680d88868f771eec3ce47f3837e1e22272c80309c91fc6a0590688cbb15ec2b68b0489ab135432e47ef84ea1f1236ac57b0da91f7e23c87d88eb315dc3ac47dd8b823dc2369c5c128da15e436946438af6190a3ecc5bb1e951f162bd857725451b562b68b128393072447341cb8b46072a1fbc5a90f890e861d083f687470cec1d143a1825a0e82035c53900d51b2636a86c88a2710dc289463b882e49421b7c5571e8506c62ba836e834f069c0d840678c76019a129c43104a519be20f866e8c67009c31947d189764602176c4bb05d9061603481848f9b0b5c44940059a7200123e3c4371b211f162d08eb88f83109c7ea47bf8d5e15bc9a347b78d5e1eda3decde919c11eee7e482748f73406c4bd44498af611223a7c5a3080e1cea2a9c42f08f216ec7e68fc90452089c07e81912096459c354874f0aa51ede2bd90468f6b106c03687408f47091441b462b82d232ba2cec0571ff11046971813487ef0e8c64b834b189d0e8e19f833118dd0e861a98cf7068e3162175c29705d50e6e08f821c809b09ac026804904390a5e01f868c82bf16ec922406ba16e057a013c02700d60fdc013862b00d701ac711802680d701aca2f8026852b062474b428d9ada0e8c1d0854e80d71e8c013806b1ada10442dd843126124f2c1d183a10736154c2ce93ef1fca40f4921902280d71e8c03585c10d961ed4146858f052a13243dc429580d61e8c3da85c10d960a342c78021216a478a146cee1052e0a5414686731c2a1edc76747b594ee16843da47b9a0d2) (ReplayFast.packedGroup 6 0x1f940e88c0284830314202832f017e0f1c2148099052a106c99a87030e0a418434d843f0fd21d9c1558c0316aa2f7c2ba825104810aae2148295087e1f9405f81c528b2073416f8b84818b02fc062810b88520f1c78885e0818b02fc14a869b080a0f1c8be8908817f02fc14a809908364cd438287030d361bec5848fe716ee31eca2c8c6d0852169415080c518fd02fe14a9459017e042ca0b8b2c821702fc96080990836042ca0b8429052a026420d93350df61a6c59d85a5054244ea085c10b15b102fe04c829508364cd438187050df61a6ca2c8315017e2fd46698b2d085e16941508cd7018b434c9b780a125c6038205fc315052a026406282ab017e0f3c0d98499065e2f7a05fc29501320f3c0d98499017e0cbc65140bf852a02641e781b30932103420d869b0b4a02fc3f8449988364cd438187050d3602040388685025d02fe0d983cf06ba434c21480ad04ba0e043ce948b042a033c0b084df071e02fc0fe43819f9a0c8c01b914d04fa03f407080cd00310aae0628429062a0a5404c841b266a1bec34d838101320f3c15543819806301c2d282a0855702641558ce90e1e08d41e28c43065e119465142ab8b4a10a420682950132106c99a86fb0d360cbc1508ca708ca23341e28c468543156c283926310f6205c24c84da818b10a418a82950132106c99a86fb0d36516457580c5065e2c5c23282df24b60a82062cb3b0b4a16cc4788203167e1624387855b10ee0aac18290ad1e4e05940b780c50cf2067426b8502862b0a54a2c831525822e6a18ac099062a3f9c5d4838111da0cbc5c2438188520a5404c841b266a1bec18a8fe716aa2eb4387855b24c621f43b38731065e430c2328b84862b0c5456c41118ea63e9a085c35d260a06ac08883cf021605e41adc1f7015a4e52196c5070ab614b20aac155085e16cc975874b03421c2c1ad878c862710bc3878de482130a5404c933119ae0cb4692869506261c54084432d8e0a1c0c189c0a125c603a204cc32d141202649608b7718c631b49d9934281330cb45048098846b4e942f54099865a0a5404c8cb3197e505c2028beb065e322c11a8cc311b210dc05683d504f24c6c12686310cca020211ac4270e1e156c8568305032203f446b88d881334b041968381046a02649848b85192a328c65384291c9908d61c092c1065a0a5434d831319a632545cd870102e21cd466b81b30c0a30dc95687d70fc61dac91980cf09be053c22f80af046a15c46664313877a1fe43ff831318061dce2d28772862710242d985eb11aa4e143f284370d52405445d831320451ffe1de85eb1e021f9c3cf88c48ff310a45aa8b85077a102446683d511cd17762ee91a08e6b373446f4381a5820a5439a93090d361384067832f07011cd69608295085a0cbc6698bf517361c042d2817110ee335c9b780cf24661e747e492b30d524b8c338c5bb0be31c84070438199a623845cd432d852a516419687ff065a31b46598381186e092459683bf009a1fe2196c32d0ce20e042148c6308062c241dd83df0be223344b48bd08ce30e04338832d10061cd408b8d0906822d9c7888c468e6b0f7c92d84050852233439a480386822be2338c405065a0e04346925b07be10a446686708fff2e6c6368cb3070230dc59683bf07be23f23fcc3df1d8d1fc61a0832f18491cd65e08b5511fa2faa338c3411781154e2178fcd1f92484a1c0c29510060cb69df8315052a0e046368cb3165a32545cd840902ce0cb49848bf50aa6084614e82108aa716cc3ce87a11f9a154c3cb914d199a03f42be87fe865b32cc5cd8167085a335ca078bf508720cb21c0c381156a10a488c86710fe2322c5ef8b852686059c3f281e31f9a1cd23f8c7f1065e318a3f8c5bb26861f947e68fc9065e1d6c5e846718ce2322c7808ca68ce30cbc2f8cc631e0231fa1c0cb09065e2c5a196ccb31736335c2d7870f0ad20cb40c8811904590cb60b381dd0be2223218ac1cd052b19c414a8cdb245e0a5466388c318960f04a01867119b60c5419683d31d8d0cb66258cc7190601341c043158ce20a5466d832d1186500c6258b43198e10546418a9302364ffc60588a7266235dc6778851062a0e065d8891119d90c56338829519b6046c4539403189610541c087f11da20c543fc94a6865b230c14a8c8318960cb465548c3852a19c44898cda914f432c83f81448bbf15d42ef476f815a3f8a14ac671052a1dbc5498c6c8edf1dbc54982948edf0a5411988e28c170f24016c657005917c63b78792852b17c43388c6d082a2fec14a45f18c1617c414a867123de2fd2305c5f1052a19c430592a908ca230a2f8c2950ce2229c5fa841517d648a45e083d30be1229e14a860b141219c465988a7186e09243388c370cae1d5c76d92271e69244638081712342404c956460b852a282447145f184920f0432b9318852b0a545e885f10ce248bc63645f19612182c2f84735a5c24532305c67118da4b2460c865716124cc463f8b0918c60f0c63d85750e021cd40e888668be3318c62b933107864ad463f887d11021d9c3d6914d01fa3db463a86550be231ea14ac60b12220a54489c415245124461a28bc091eb1e74443460b852a48bc14a88f51222182c9648345185d182e9648913085e4b249ef834516ce310c1e188870b4a15d438087a1243e1d9c3054913868a)))) (q (q (ReplayFast.packedGroup 6 0x8b643885c10c66055c013825482af148c22940139fc2004a09fc79f107249e2047c5a11701004e0ab808f05b6004c09f8a93190904fe5498b0f0af601845be85a30b820c542d58c4f19221fd42e44013811e004c5868a8f05b6323427e946710721e7c41b8fc90af616ac09f8b7b0b464be462686eb0c6504fe0db853c802714f416d808f002628cc58c85ab09fa06dc56685a325ea172c57e88390c661e7c35982868027004c229813f1f7618cc1168a49237e3c6c143883907c21a52116c453045a18cc41c88170f3e20dc7e4840f0612168c375d2630d670f8410b860f819e307a184cb87170216841a8885516b504fe09f801314fe06a40db8a491e3620e43cf8887152904fe0098309027e08b62e684fd170e3c6c654413f906e20e47e4879f027e4bf46298c55109a346a09fc839102e20dc40f843504122e045c185ab0b424b140c88253045a183c34882e28027103c00980270af604fc53f8a49237e16ac20685c910721a563cf8d1b152904fe2bd80270d2a16ac2d192f90b923164629883709fa1fcc09f8fc90e124e8234ac40f0026009c5c3834b16d514f616d808f02ae2c3c2e087570af64c2451242db85b62a4c16d808f02ae32145879309192601845be85a310f220e440b841b0d361d1437d925319210b6ea2c82da861314f406042db811e055c2e08a91190a2c3c18482db189d0c262bd85ab25f211dc5be408f8612505c1848a930612023c0ab8b1b0d2a32c48db888110263c6c9608b888d2b1a5418446699bba5132184cfe1011e055c1848fbb0c6619a48df876a8cd33eec3198669085a1acc27e88d1114a22042d1881328ce2b3a359c29f172519a67dd8633085a5164310c29f17110c2604786210cd210b41848a35237e1edc55343098b560c245928aff031a2b3a184c5ab0c4a31941848b928cd3023c0ab8669036e2a72334c1b7011e18840ab833f196918c621687b68c43023c0ab84770c621884a2c8a9c8c63516458d4621a8b2316c2368b888b8b2b6c97c8b0a8a3b19a489642a18d364cd437d82a0811f3f84047429f8b460a1a068c56d172d023e28e80d102ae023c14f81b7145616aca2c8adb11a213f444088130b89183e10485bf0b3e141420d87450df61c0c0ae85190a1e08b422f800f2182138a047c29f28b210d4307862114ae15ec46888811026173427b8a4f0b7e3f4c7fb808f066611a47508a468c435164359863128b21acc37585a1174e2eac31091b68dd72294170870f175d1ace2bd86b30b4218945d546b385c21c243f9460f836e0a7a254c477067e2cba14fc4a9149a0cfc14f8b9c8a7b10d41e5944325fd004e730801304410346068851d8b822a4c20d8209023216fc24e890e81a31f5c06885a3085a14747b4904705c21abc38786331901147621685ab0b463da43f140d18b7e08242cf8505004e168c10185ab085a1eec3f8865d208e0b842e487230d621acc3578839151a2c2c4d2879f102e05a4455851d0a360344375860f0a791eee21685ab0b4610343dd904725f217243578839157e287452047bb8f761b2a3f8cc7d114a2a1a3f1c5c925f2411c41c86af0f3e2afc4438a408f7710b42d585a3114a4bf43dd86d28faf083c14fc5bf0412115c14f47a58ac2168c422476b8ac2211239acb1f0aae2c8234ac5bd023213bc390848311f603849b746799eea2e02229c6790ac6114a33ccb130aae2c520abcab502ad18c62bd856115ad18162bd884e8bc315842b68ba68ae315e441a4503865e216224ec3e5266906b62ab904682af055c0d68a8f068e313431985610e1e38d42d18fbb16f506b60ab849d035a28cc281832b080a29247dd8a7e835b10f47f391bf035a090413141ad9fce29248df85ab085206b454a856d1c6a1d3c38483b71b61140e2d584291466112426bc5a1152912760ab849d087a170416d44ab8b4220c224ec43d093a11dc438449d8b7e08241a38353053e31620abcfe10676055c212843d146a1274254c47709473eec438449d949637a45504241848249e20abc33b093a055c21e802704c616a47f391bf09461724120c241106d128e21e82ac82af10f44388fe7237e10f4a0d83db02ae38d438489f482af055c156c56104c5055e2aa841b035a50b423c91e3055a055a24ec49d1f7611dc251449d867610f42e0849d05b6128e21e8870893b46fc2df842504120a7c01386331cfa1c3c4e34499884a0a1a18ac6a7120d0b7e3ab83d685b71a9c22b890685570d1c5b9429f883641849b7933505360f9414ac03f21810a1e93c938b106d09067e48888824b05840924219867642a20fdcf572061052e078814a83a33b3494e8a18828f49c44728146826704cc0e1c1c3094612920e1c49d095212ac7184133a5aa38e203cc079038502668fb809882170fd41fc83d50755042610c816103f607dc057858680af1a74869805725c61adc35d812e818b0fd41e781b321a63e0416d828712bd02fe09980a12841026614a9459017e02646368c7b08520f1c4fb92c116ed026605f82950132106c99a86fb0d3651640628cd302124b049848b9b19ae10340b485a525b220743d2923f09c1042614a9459018a334c05f8bf502124cc45cd8cd7110e07443ce40c5817e0a5404c841b266a1bec06292c12612042c2148bad0e1e15a493183c7247903160628241017e10a41e3829f13ee) (q (ReplayFast.packedGroup 6 0x2eaa15bc8ff01fa4bbc157c5a30b422eaa09ec33d00c5034612e8063018a01840688b9d027a0aba068c06304ba031403085c101a20abc2aa8907284e194c8f18479015e04e426942af8b4610ac480933a81a303443bb876484bb004c03185c1062a034a0d3c5bb2575034e069833d065e2f4a069cbf706662f22066cf7519a90316184826280c70314066945f00c5031600d8c85019a03140778b7b00262f5409689ad190e16b401b8f74819b006c0668b7b189a168c009801b17aa042400d8c870036168c0098bd50b5a26b403181c51eea20dc41c8fcd0f3e4e648a6805d01a5060621385a30b5a15b47ba92ef25da20e402e879f01a5031600d801317aa2a3c0628c4d0c663eec5bd817f8b460422062c01b00262f542d680cd16f64bf43cf88390189033600d801317aa321c2d080cd02133a0c93c40cd8036018c643856d0b42004c5ea8c89085e411c99d86a901fa16ec22c92e8818b3dd4643405782c2015a01bc5a3084e16b441b88391f9a1e7c7da82291f6e2414a45401b80c6004c00d8037018a04442b0856d194216b47f380cd0ada15dc2aa83d921a632647c2818108f218d40878f82819b1a4c2b0856d0c662e0454a818d18a503167f3808f055d01d62e488371f9a10bc15b89c680af0f6420782270452064407e81f706b6025c05183f9019a274a01bc03700ae2f742d48fe71692168c1ec9279106e20e440f879f050e108c1f0821517b605849628a0703221c0c3c4948d2409015e0888bdb0b423f9c5a48be10b563dd441b8839107606cc7e4879f0ece1e24384874b10be0f84354821502c2281c37d831b23c62f6200dc0630026006c01b80c50db6434c2aa85770ada326402b808f02fe069c04f86d080af15b42bb8c990aaa015c7f380af17020f3c0d981fd02c23edc4b2879d0e4a4cba02bc02700e900de2b68bda8037004c00d803700c6015c7f3808e80eb2a541a38c5280af015c213841b0b5a018c2e488390f3e3f9c03a8287021101d621382870b5a172441c879f25de109c976805d106e018c0e28b8318aa101ca4582e711d1015e6498e6d106e0dbc648403797ae2f7421482870b422f6a00dc01b00c6004c01b80630b5a0c047f3808f0b9220dc22980750d3a106c1e7832300ad01d60318fe7011e16b42e4884308a620e43cf88371f924bbc21392ed00ba08140e2904702aa09742038fb729161f840a98033018601d212ecfe7011e16b42e488370836434c5b5835d079e0d045ad825d0575114e047802708a5023e2d1808e88a7109c2d6820500c607142e492ef25da20dc41c884300ba3f243cf815508a61dfc203948b14fe0b9c3f0445394920d1c5b54301883616b429181c5136632442d08f75085e4cec9768837107201743cf83cf06463f9c5be845301a6313c34e805780ae0c02069c40d1e52034c10a80330be9114e0138a9125f2313a01bd0d317ae106c5ed84290b4216ac7cc89c7208e20e438486a906ba0f3c0d9879f07623f9c5a4874f1f6e0f140b08bb51f864d0412e827d04fe1c0c00c80731c4a007a00dc037003603162b084628037004c0318037003603120cec4170339006e0318fe70036325c6548b87084e0a7a00dc06308a6006c2554109970604247db83db033b095c0b086368037006c2e0831482132e0c61183c50e9d006e7f384c70b820f3c12a85a3080e3434977801b10720d240c8819d03361e7c4c181091f6e00cc9a780c309d5131e1a48c548957018c7f38c9316fa11c67418d0c88a7170418a8870870313f446940c597ae2f845ee85611fce2d242d18d0d10721e7c7db948b069e05840678bb50db2218a01bc0630026031403180370aaa17043ab841b0e861d04348806d079e06cc38b83b10c9e153a03ac67d00e900de2e0875700c6106c2d683150e861d04348806d1fce0e0464b8b87084e114c0128837076e0f1401b827f184d0e061c084270b5a114c41b8349069e30341e7860888a7342c33c43818eee0dd621782a08613009c43840c5a1a6148c2e08bd717c2106c1a78bb506ba09743ab8349178a18cc3518257018a359c2ce406380c60c246448063161a004c9988bd48613018c586857b0612004c5ea842f06ea4a4c5bd85a305410dd60318b0d00262f542bd85ad004e2a3c62692f916f60c362dd88248613018c586801317aa32140e48b7b06124cc464481cd00c6009c547834718990c260318b0d00262f5464281c916f610842bd83c7191a0d4c547822302c20dd41868c88857710bc1c04063a45e018a150d0a304ca4cea13bc59b0b9108b6218835d079640c20ebc4fd1949055e07e82530f123cac38a853f25d242dc341895880c7004c0ab8063045a106c8fb84290daa09dc56f8b130b5a16841508a0f03ae2c5213bc429039a09dc0e48b6b17021014255427797b637a45a4422d80c62c3c2bd8bd70b5a106c8fb93350df632441168a0f044626bc41c816108be0aea031c41b0b821d5c48387410daa1a84348870300da18a46ca83d71e5e148c240858f1e2a4764243853508e225e475988051dd2018c13b422d97ae2c3c648822d0b5a1ee212acb6b06922e1a116cb0f189e32444438b7c82af08b412a8ffd0e061c142e0863302ae009c512869d017e0a6c26d80a1017a131c37242db8836418212ac41b266a1c0c382869b06ba506c1e6936f0142136c3e5851d0dc9) (ReplayFast.packedGroup 6 0x3da46c4407580ce0da4058884b00ce0da405885c105ae0c547fe86a704b61fea036d047138e4cec7aa92ec80cf019c068943d05223da2033c07500ce0da4058841b28b24cd4227870301021a1403680d9025e0dfc2e0858906d202c408f82851dc208e40bd8427053e02fc56a417b960e2b5c0c08b38825f03445718b2b085e0c0206cc0d900cd047e068836901622b1c1848e35004a1c241db84370bf901d62bd80752662019c1b480b1023e04bc75e8f6102f62212097c07500ce0da4058812f0b42072499880d9174d04be217812e823f01d424c806706d202c4224820708323d8425585a119a24cd4227811f086e0d74381838b07ae1662255cf6102f63af4217836901624bb499d89c7032203f4384938f003211fe21b82830d89112603a842f0932019c1b480b10eee04be34d92ed208e271c0c886a90e121a1423f812e884b0644432407580ea019c1b480b1089e106499a870301020dfe7b0837f07164dfc2124075893203442d583090b9220e43cf8075085216ac224832b100d0a462178290893351640334479812212042dd80db09e90f5e38b903880cf019c3e284790fba019e23c806706d202c422983d68427168c97b821288f31704917875688a7046c7b6444f8bca179c47c43fb87f63db2212cd710269019e2e0922f0eae113c797858f090e0da405883d7060e109487291e31e2a0c740338ee8884b17043ab844f1e5e10942c7444f8d96509c1a3865c884b3db41eb43fb8b761c9a1fad08f1071099e1a38c1a84a70fe41f7939c845b10342d18214843f198c333801e827b17042c4858c81a30da411980b181a202c402b80630026099c291843107960fec10f813d1ed208b441b836f1a1a2b5210fc3cb06ba081c07782c104a6403495f8deb1ea20fd410f413da52604f21fdc35d07f640c441b836f167a46bc51d413d95da2b1c2b0813c87f72bb451684fd0ac24c5481640d180ae02c40318013266203421fac5ef22710346a2c80d10612211a068d29307d2114a058c06300ae034405883f500260fec24c85a30b422b540e6870f267a28ea1fdc425050e168457343f580c602c40098ae300ae10ac180cb29017f168414340b181a2015c03180130ac6106c99a869b0df61c1438183f5084a02c47dd80bf033220fc2c9844e817f02fc18040b187ea10941fd83f5016250da1fac3f508560fee68387ad110246da1facbf107d316843b5438f8cae4d42180c30910f220e43cf881706020cd45a28dff17790c065a6925317e10b7e8168cd485772fdc1738bf081a3015c051c5230b820b7a03acbc917e2221c5a6405781a2099c02b91f70c65015e009806301a2025c0518075056e015c6408b750b4617ec3d84057856e10ac2d682bb175e168c18080570bfd0c062d1851f03510aee1ec840f0576168c3b681a9081a168c2d682050d5e23441f4903510f60d5c0c8879f111e0d6a15dc2b70bc20c0203ac01300c6034404b807501450ade949815880eb0adc2d185ad05763a0403a42bb8b4617042c887b0856f0adc9498baf06662dd215bc45507ad028e6048dd901464a4c09e8b5281470cfc0d4409781a2028c08880d101460e3c04b41558aee31c202bc8390f3e20dc7e6840d1e5208540678056812f025c05180631fce07140aa85a30b4246fc8d78baa82ab009c2d68155056e2afc1fa8baa856f009c3b682b682ab009c21585ad040a0fec15d8617151a15b47ba82d3081a4cec97688370fb604147e4815485770aec7648a5687f715b43d843f58a2a31f2051c09701460344a2c806308560fd4148c5ad05221f121fad29312020a6e21585ad04524cec3d685a30b42220495a8baa8147034403194590145055e03984e0814710ac2e0829b0146168499d92ed01fa06447b6858f1b12055a051c0270856028a14dc0270d960cc432e40a381460a6c55f82b786662a1a14dc5ad1b4a3f3441b85cd09f213f467040a38b5a0a4204bc0d100c6004c15b847907b2434c207838f1f4e11141fa829b0146025c00c80e124e10e3e1ec840f21a623fc08a810f01c200640bc84dd014601440fb8201071e0fec29a4479a8b2009c7f3830905b650d4452846d8ada301216dc5ab0f6229ac5e992f916ad0ade06880630026516415b82db08da47dc5e9446d85b64a4c2dd88ff0e42045407084e10d4e50f409e8b4685b74a4c1998aed16ae15ec2d585a30b9220e43cf888718090ade16d8027056e2f4c5a38a5b0b46229215bc2b715da29ac2368b56856f11e427e85ab11324bd415b4479a37e18c451642db88a6168416d4453980a29943128ae685b750f410385bb0b3e10b44e390470e121aa43c4854109d9034622980d104c6106c16d869b266a1c14381936f0536136c05087d11d35118e8be80f10c01114e06c80d085230a447b640d98b76106c16d869b26de136c99a829b0e42012c38180d900d203b606380188163106c16d869b26de136c99a829b01e603b47ef80b12845108e2b68bcc8613168c15bc5a116a1097608a88ea81a30314031806104ba034415b8309175e145c2d1832388561ba2184c063018a0184068833d056d0c065d382e78b421ec215bcb992892168c3d88cd8827b168c3d840d184ba018c06280610b82034409e82b70aaa16ec47f8315022a043c3ab89070e42038400c869109ba1ed42348481065e1ae463b42bb8ada))) (q (ReplayFast.packedGroup 6 0x109c2d6874f25da17241db819110721e7c8c28214849f093c632834f181d093e1a4824e850b0744142829116e6155c2b58b751eda2dc2148c29106922eaa148c1d10522066a142c2850a3d07f66028349179907467f0802903fa07442a0853508da2f34224832f17b511269c885bb1bb107467f0853d03a107f60fe8fe10b2215042368bcd08922fe47b68dd88a832d442ab856b0a811646014853597ce155c2b58be91eda2f920fecfe103fa14d22c6c0d310c515065a78f6d16a507f67f083090a8207f45e685f9234107f62a0846d03f914763d88b7c86332d345f1846d17e100962aa8fe1004a0c643bb85ab0b9220dc41c8fc90f3e044428b92b3085e1aa4265829d0acd132e3bb9023099504467e48fcd0eee04b40148be3195e2e2462d89cf256645349cc822d1e521034354815302de000c81182d3022232c218cc555004a147429e84270b820c6429fc7e525b90c6634d8fc925661aa481184f10632136a29ecfe10612100c2d58429139514762aa8fe103a216b40f285a30a79079621385ad00522e345b685a1141e1014374873b03ca20da0e8c02906122f1c214832f0a3a411a012c1d10aaa04b47f0853f004a1ddc2d585c9106e20e47e6879f0a2e0814217858d0816468492c85670476335401981630f6206022c6c42f0eee15542a7c2a109970a1c5cc40258aaa00942d6854f0b46172441c879f0995153e2aa8285850a1684157834916e50a1621385ad08064bb439d819107720a12012c5551fc20c242a084291c6a411c01280d30e121aa436783b717c2086c43a4541968e0d245ab453f80523f842aa853f17c61ddc21790470d52408c3108cb08a7f15547f0851f0b4614d42d6853d8b9220e43cf853c8a6b00a45f68349178d147e0148b93098f0d245b641d18aaa00a42e688390f3e147c26387770a6a46842b380cf029231a4619824903a114d6014941116de1456a0a945516bd132e2658566898f15542e688430fda1bc42aa85cd10861fb441c8fe10612131ca0885148a3f155401485cd10721e7c28f87771712316c2658f288a3f15542e688390f3e3f8428f85350b4614f6265948a8a6b109c2d685cd106e00a45c68b6d0b421014197873b03cb0794031451f80520c245e3832f291e14761a080630d524b945db4517969a46845f842858336235c1428b58898f1e7c10191a10ace49642638bcc8a2b2d1c1a08b448a072e2c54f92fd18b913d64448c5a89d7408400944c7881210a48a794328957292c7808a4c893345a44bf446da3421e7c41c856d0b2a0ae21f4c3d5259d0b86984826284b71d5c3a0874304ab18740af419b8a060952088c42b25da066c99d810304b60b82014c3690052015c00981110932006c03a8fe707d22d42088c49906d200a400d807502223f9c23685a10eee0cbc5b943d98202484213bc5a10eee0cec528411186d200a420d849900ae148c03a8fe707b21784088835d086248a413b85a1055e37ac5b186fb0e1e40c432b88670e5d09de1b4805708620d7429185e100ea0f642d4827684b71c4412d44998b460da401480570ed6006a236c3690052015c1c7801a875b168c1c7c42b050d0a161a4834116d108e6360801e82f70f6c20c835d2326047c9398183003102a621384050b5a0f5c2e4407186ba348a014c0751fce00a4054823300ea08e40bd8bc908520c241438071179d08e6119802901522f4c2d58233005202a45e6841b00ea108c7ba883710763f243b383cf025e3f0c37d8239179e22249548bc8847310dc11c8689071e2eca054c029050a02a42b085fa815300a41428155083601d4869835d079e49cc097811f036602a400c4301821231aa142c30100522dcc2d08075085e271c14387090d122dd2014c285005101c603a841b079e04bc7e1870306ba4d0431b9273086e06cc03880950b310a1603a869b08360d741e7843724e604bc7e1863726821c0c04a859901020a141d6863f0dc911262b581fd86923012014c233005207f4224834908d911260fe843d046600a4184841b00ea17043ab835d079e10dc0978fc326821c0c22482851b2a1662224c07506ba0f3c21b868b075907f6119802900ea07f41198029061201d42d585c9106e207c22492a917e1112603a82330b5610dc1e7835d0836170495487570e861a443da828507563e040c892c517e50f5e39d837f83ca20da01bc77f084e10342d185ad040a172441c94c7006d0c0621785a3060201d20bdc41b07b205ea180c9c725da1c240c8875e8053119401442918b4215b421384050b5a4bbc39d92ed06920d0407e83b703224ebc5b4425b8b5a172441c8837040a4bb499d94c70fb601743b1423984f23e020c0d39900064532014c0750052106c0c042018b9a172427e82ae83030d741e7818082ab15b40aa41fda55219120c0c12f272900a601483cf00e900a603a80290402106c097417b8ea63ada097c35d24e6047c0bc4029825e01d42e0843706ba49cc20d811f02f2090c38181f70366161c243900706ba01d4939811f02f24df401493410c6e10dc18381c50b8202542cc8629050a1d5c70e8efb10e63ba2097c5c100ea0d74939841b023e05e40fb82430c6e4d040d987031a6e161c21b8095272e166208fc20d102902a62c180a903f903662d0836f0a0e45aa068c56d18d1019e033802706d202c47f685c10b12) (q (ReplayFast.packedGroup 6 0x59421782290f521e7c199821680b703f454e8be3195e046c031842b00b5085e03191a119210176003805d278200947f08b4d047601767f08025169a16b400380fd02362df421582291f9a20dc7ba8b96804b092402e82170b5a001c07e842704523f343f2877f004a00a496e8a808493085c012805d0b4616b400380fd084e08a43d4879f2916033c3bf834926de00a455391a1157d085e0128fe1283e085c7f0824917a6009452d829109f22f2c6e4834d17650a467f0821700ba00a45e385ab0b46172c14888388493009410b824885231e7c8d08bcc84933f841a98a5a842f009402e8fe100520d1c10b4025800e00942d680fd084e08a47e687e50236092496e8fcd106e16b4126c0291eea317a124c427065e4b740314025849a01742d18fe1005210a401282bd178d0096124824d000e0a4408a8fe10a7a37642dd8024849b001c7f0811b0b19092608d800680bb001c07e802900ba09242d6842704523f343f2824d080a0d1c99583bd149509267f08b4700ba0d1c521405d800e01742d680fd084e08a47e687e50052046c124824da5ba2db2124c32f2686018a0bfd2b30d52093202ec0071fc22d1c08d832f169100962f8936e800f01740038fe1005200945e48c5b02fe0c64230417f8b460c02012cfe1000e16ac02e85a3004a09240bf92e725f21e7c23082ac82ff3f84012800700ba0924014817f04c61184555879f0e5909262d58a6125f24bd427c824917dd0c663cf91a118d109267b682ac820f11b4555405d800e00a45b78025149a0c64a418b6f1712293435f890b25ca2d7ca0a805d0492399408381371c110c667f08007169a009411dcb9d10161ddc52691af16fa10bc2d684fd0b96227441b87091f9a4e640c883e8800f08ec003877f1fc2009418c943714b2413c70386bf1042005405986dc86333f841a3877f045b0d4c5e94007845a08ec01281c500520c64363836d1502001c543436d8b4600a41bf832f070a0db48d08a9486db16b43ce879f1f9a3f2441c84611f6a524c1b685c8870b1afc9c884f1064a439c34d84db0972461a1bfc341065e29c49d6806286db14a40d44319845a00941b68a8d067a29fc1a7831914d90db64388341069229f418cc3d50a6908b611d8025045908ee11d802500520db418c8b6d06762dac485828486db08ec18c835586a62de218cc34704750a16780826284773f840128a430b5a00a44198a4b0956098c1de8473204508b67f08029042f297c2368a6483030ef43bd4037806e018a0aac5ad0b4617243d880d682930e0c035916681af20dc7e6939910721e7c2d1840d045a3ca406b81531f9a0814088c42f0476060201bcf011705009601b80250222158466881491eda33220a4c4870ca504462b68025806e05540e885ad0eee009401485c910721e7c0888caf172e31a42b380cf029230cca0a82490ed21a6c7b54111806e07442d687770b9220e43cf8217234200dc0e885ad0eee172441c879f106e3f8408842178b5a1ddc2e488371f9210bc95986a9099507467f08029063105965e48bf706662f5a0aac155006e3f840b288ff289105963bb80290632059466a87b1192105962d685c910721e7c0148165234232d43d8806282cb14745ce4155806e1ddc7f0815502ca2fc466a842f03a233247b6944883cb0e149cc41d18abe13dc66889bb209105962b68155860e00dc3bb812d1fc200a40aa83190b5a172441b88391f9a1e7c0b28caf13ca31a42b3925901ae058c0c04165806e1ddc0148fe1063216b42e488390f3e20dc7e68155060e04b48d08c5b139e08b4794816502de06020aac0370eee3f845a6842f0a9d01765b78515171100de01281d1050a079401b8217080e168c21385ad077a1cec4e680af02a9001e2d184270b5a46840b8879d0f3e09144b28fcd10720ee47da822906de0d5402e80070f91085e2d184270052317c10b80630ada1ba210bc02918be15b42d184270b5a1d3c1bf85c8806f079401b82170b461b1c21385ad025a07141978f0125ba15dc3f287eb089250fa10bc4070b46109c2d682050e9e172441b88390f3e085410b836d0d4900de0f284070b4600a401b85010a3e018c122829d042d147e20384270aee32dc6e480af185a0f144e64501880e168c21385ad0e9e4bb42e48341076e064441c8c2d0f3e02b48da8214806f15b401b44499f9a112201bc32f006d0a46197806283cb109c0f282910b4214fc7e484270b5a3c043a689bb174d0a4614881e5084e16b42e485010a7e109c2d68fcd1f923ed43a5875b0a5216ec5d345018b5a0a447ba4449884e16b47da850104510a460f284270ce907962d68029171a0a447e68fc903ca155c3ad85bb171d0a4641b8f74850b074401282850522112428f846d18fa101c2d185410f3a085c1a780cf029230522a0c4270b5a3f347e48fb529261d3429486a9204631e228fc1c503a20a1401282910892147c09683490a820cbc6524541942a101c2d184270b5a0c1c2a087e50fce3f343cf8fb50452085441182168a834cac1a083b7188a14d681f83f91125147e2d184270b5a04b48d085570ad61e743cf8fcd10720cbc1a48fb50452172c280c05d0a02203c003c7810f16001a224c2910052112462f85570ad631847b68c5c889300a422483491981112614883490ad6155c0148cbb1eda3312148c4070b46) (ReplayFast.packedGroup 6 0x16b42b7816b12f60794823933b1072292435480fd102e081c3fb859f01161414969427389ae0422114c5ad085609cc5538d6b11021eb4409822901fa0b4c0d486331eda001c54f857114690b4e440881306de2a82146d1bf050d09ce1c78633000e06a41398a8d08120b4c14685a1157d0a36520842b0b5a081455f856f12f60794776933b064620dc52b86a901fa0c4455887df0fb2081c3fb84311572013c29b82eb0a4a07ec28f83d1051909ce21585ad1ad622043d68813045203f413985a103523db4a168835156509ce2d6842b1ad622043d682290f62155407e81a904e650b21c7c42b071e0a1c8df854b266229021c7c6af206a06641c791bf0a963eec1998a308b33167c28285e28b2b3eec01445918aae07922bbc5a106de141c2ab8eae845b0d1c11640e381c6001a2b6c8ad0ad729041a38b0a8abf2eec2658b508a9f168456a44998b4212647ba454b9f76001a2a0c00715b90d8e3968aaa811b0d8c046402594a20094522453f8c66001a295c0872406195429584cc80cf019c51a453da7820f9229ac01523c114a63ef879c8a3f3ddc7b984a71c4114569b781a70ce113ae08d890a86ef155c6f342b98a0e158415c42ff913618ac10bc16702d62e5a0cdc21716f9036620183bb1072210c3e987ed116e0f8c0cd80f30d4e0bfc1bb8ffc806f036401b84eb05de1454949851f26622f8a28fc0d9006e13ac1778429050e16849988be68a2b516406c803709d60bbc28a8be3112e2e2228ac0d9006e13ac28a451d8b422e3228ac2ef1e2214069988b4a89d700dc27544f18ac616a42e488430fda2eec4248ea3169900de9609459006e03645dd90210295132e2d4897b0b421c048b4938c806f51649608036853f3c049988bf0806f03645dd803682974cc47808b4c806f148c01b842d050e16847808b96806f00dc5be40d9a8b2052c14f83f500ea1a6c4d78d2508be1bec06c8b1e853f0fd403a814b163610a414f8ace82972ad41fa8f010ac22b8c387842f138e1a6c2d1917d15a1045e08b814a896b12d458044b995b611b459e44b59e022c1a22cc01d08b1118e2d6842708c512be29181a088e717043ab93e1000d118e1de943088b30f6c0bc863a88930f3c1cc44238dde0d9a1fad1f7000d0fbe2ad85a681b3155c06c43b98786177a1c2c6c70dcd0dfe2d2925286e316bc96241c38aaa070a1b6c7c52725025e2918096834f04540d34319841619b201ac20900690c060318c8a85df071403a40b186d202c202bc36900ad006e1b4801a859b0ef41b842bd8b4212ba156c2090a950aa620f89608523082c301426d8e1e45ca0bac1751fae00620f2c40b03c9060627e856b0301096e1e0943a849b104c7ee42498b5a3a7a11dca6506122d4497e879f107208eca2c8c04847713f4a3f41e58b4205c40b241cb9696375c52f41818112196425a41658b5a0fd42e44147885e02fa003ca09000d034625382a905dd03362d084270b5a0602012c7010a4d001e003883701a203342d58f7518d1001e00380d11fc203345e4842f004a2a0c2d58fcd1f9236941148c4f01fa242c11d40078052001c2e08147019a03440128a831fc22f2463784fd11a6098a0a3c421040e096a083c67b0d6a1f3c42e40cd80523f84003802501a203340a38165020e057c131836f24f21c3c2b0826d060a11bc07e81011cfe3242083c165004a041a0afc421266a1a6c103815f0a224bea0b2c0cd1fc203442d5816501a2001c7f08421266a1a6c01282070052072c13184db0c46057a0e5c8371f9220ec3b3802917c61bec2b0870f236e1cc43978bd7076e0f043288bb904f24b5a0a3c5ab028e2984083c42f106e3f347e4914d2566498c07e86a92046098a066c5c10eae041c06885ab004a001c014928f25b6072c06686a1040e13f42e681e50a4651220e5c1cb106e001c2e08757251e1a8496d8029004a081c73681e483a30f5416641cb820e3f84068834b17ed05967ba8bf0820f3f8406885ab004a001c10380290b8229843ab928f25b61a8408388811026051e7ba8aaa820f4bac0f240d181a205947f08025028e072c21385ad000e081c210810703a21f947e68fc9045203f424e85bb04774bac13141d18b5a1bc41264107840e17043ab81d1251e4b6c3f286a1020d074621392dd03a1041e0148fcd1f92041c0f2c15f04c5041e1b7810718f90746014835318c9072e5e685a10846345a0b2c14701a23f8441b88430fda05947e685ad084e08a407e8fc901a2009400382070842072c24e85bb04c6109c7e4802925ba13d20e5c0290b82096c13184f508060d341a983a102fe306a0b2c8430fda00a49a18bc6828f03440128fe114b62a1c2d68427028e50ac5074147805219d454040d1868e034401280070052051c0e881cb02c9074641b87d90b7611620b2c5ad00523dd49a18aa0828f098c736883706de3c04550410783ca248a068c0251fc200a41a38a5f286a29941de84050b42016e2d5805a80bb11342f6405b88521cea012c00728720fbc95e817723d203c4938814702ea118a003c05b00ba0094003810701fa0342083c02503a1034634d85a3085e453499d87a901a21e7c6e68f2880b70174012802900b632d42368cd480b70174012802900b6316c2368c6880b701742d18025000e3f84014834b00b6041c7f08007004a017407e811b0b56))))) (q (q (q (ReplayFast.packedGroup 6 0x2344a2c8a4080af052c0b2801b152646fc02b416582ca0cec0a58165025a079400d8ad10b46229459782138b7e082422b93c1277a12720f2c0070036115c2394165829605942d5801b002607942018213061e1aa41de93848427006c19e8a4108ae08620f2cab5146d06b61fa80070c66293415c8aaa82cb10b41fa8275000d052e00d81b70036052c19d80e30951052e00d81b700362ad423b854b146e0cf452041098b4609c2066c8171e3902c60b58576812f145447f40638b4209da00dc01b07ea025c058806315be16ac0668d2b1691033604b80b10b56006c1fa8adf00c64a4c5eb8ea30fd6204c4bd8bda816303342d5809700360fd405881090612052c0b28be70ade05a43d88213053a2fb20b2c42d0b564694138879d0f3e3f2441c88d112f63014a2c8bf082970c2421685ab16962d442b782770f622d34a2c8b568213033404b801b07ea02c40a58be70b4215bc3d8810917d9052e078929302ca23cc0a541658b422fc49b7833d1809052e21685ab0296300413b8bf2829710b42d580370ac60aec3d882771809033604b801b07ea02c41fa8ae715c2033456391a10f3a1e7c7e4883911a20dbc576851515d103361fa929315c60cf40e68aec812f033403185ad012e34ac00d80cd012e10bc0a581650b42023c4798ca082cb10bc0a585ad02ca2e045c1856f0541059694988f300c6328413b8c928297018c7cf88af0b42023c9498c90812f033400d83f5012e2b3403183f5162616440f291a1162a14a4321409787ea2c4c03183f52526025c58740cd803603340d6814b07ea02c40b281c907ea062401b83f50b82516428a8cd10b12245a0b2c03707ea145459c846d1641052e1d685a307ea02c415e814b08c2069c2dd88ff0f3e1c8407e810f1abe038400c829b09ba15bc2bc8469196d052e2d184c102ca32f40a58cc482cb168c20591a502ca1e742b78fc9256a33aa15ec3f50162170415e81a70b7623fc39080fd021e038400c829b229a13743d6846911024ad4a3642bd96822ce459088d1264246820d6c0cd00360fd405881ad07ea00dc15e842b0d36516401b851509b613045d38b8f173215ec22f82cc857b145456b41ad819a006c21583f5035a0af416d85bb034e23fc39080fd021e038414d801909ba15bc2bc8469173d0b6e5d787bf174d0af61fa8adb23ee0ccc56541ad885606b442481991c8a0aba0d6cadb15aa1abc2d081ac84ef100c32340cd819a006a084c1cd003503360e6929307ea02c4066810904ee23cc2d6833d0f460be213bc3f511e60cf45a04109a52603341fa88f30211052e2b787b08213170466c8cd108ba0b9a066c3f5019a042442488af0332168481a86af198104261fa833d167a16842ab8322819b148c2e0845d019a2124a0485a10f5a220416f40cd965e0b9c59440978806033200dc0970212297400d814b178a51641a38bd68297025c0848063003618cc780945917ad042600d9459012e042413b80b10296507a146cae317762f8a0a5c6330f4a2b1c0a58b4a84ef001c3198109012e10b4184828684eb0a343194229a782408a102cf01152104968f18b30812f006c0848097040a001ca2c842f0b5a08a404793c1024a098c2dd8f6d0eba190c6874229800e16b478683d90f5a098c44087ef1d92168c13b4205885e18cc1ec8125811e0a1a04bc5c1021210bc8df80970052001c37b81890d964cec8238e8f01fa1aa47134097a37e025a084c01b0d36081c2ca8d25260e3eec003924127f204242919139007904260ac85bb07c9041e5508f011555025e084863280af10b408380068037006c02b8c050b422f842168097024a001c38d82da824b30142d08107850e18ca04bc01b00ae30142d08be1085a16ac1038fbb0052001c5f68aed12f620e440b8287181216ec2cc405780ae13f400d80970c66001c2d5810700c62f6c5e28adf0b4215bc4bd8347057a20e441d8bd70b8e1f4c3cb876702d6102438083c306f20774398835708620f449154107914a16841988bcc812f006c02b8097000e041c0318adf09962f6a083c4fd114a23442d0888115ce204c681409789fa3ff437d809700c62f6c1bb83f7024a2d2204bc8a51f760c2202bc5ab003629ac52e8d6b1102204c02b8633000e28b44bd8a6480af006c2d58a6b14ba35ac440881306de299200dc1070036015c21580971e1a02fe3d6888124c5025e04b81070036015c55f842b017d025e0838369012e006c3579035032200a42e08ffd062a1c0c795948d0f11041e13a82eb0452041c3198007163232a40318ca50ade07941868b86820f329407fc42f0b5a08142d085570a0e271c99d90470e461c4c07f810685d70bac3198007045209d419485a1011e0c3465043298c66001c27e842f00c616b42e5904910721aa43cf832903120e048d2818d15f90e0603185c117062e0456691e30ade05ac2c78e8e865318cc0038311861a0562045c2070b76478c3fb83290e42013c045844d04aa138a175c381045109d611491af04ea168478687ad11024acc3548fcd106e10ac1578fbb000e2cf47c38ce123c6228213ac27504510b4e106812a84eb3b2478687ad110246bc7e68837085616b416986d305d60c444bd827519d50c4613a8b4085d70dbc2b18b3c85a7001c139c5610c6508a611484d704e618cc0038a3303522a542dd842f00c6) (q (ReplayFast.packedGroup 6 0x158c04780a380be000c177897b0b9a13f4660408f80060bbc02f88371f9a1de45e3834b17d9022e02f800305de2a7452f8aa1085e16842b78f9f2676022c851405fa582000c047805f1e020562046c09702b1017e02f94590119025e10386bf012d0236001857b002608cc051808c816320ec3cb88371f920f440e7827903224674163408d8162017c046929302b2000c2658c04811b02c402f929302b23eec078834b011903c600184cb179902c6046805f000603c415b85ab0006004c083883712f63e1c2e684fd01623382083c5bb0fb2120c390854281e3004c42487a70ef206642d084fd0f561e5c96481df1889023600982330119022e04582b6811b000c02f9293011a023c15b40b193fe0fea046c4cb2662299202fc0130006017c44582ef08421a6c99a804d011a04b4058815900060bbc0af40b1838a0bbc98386fb0b82148c05891390b1231a4136870f0a65023600181c500be509c21093350df64fc4009888b0b560bbc0788107022e2a0c55581a902d625ec68481bf0b7a20e441d811d0fa61d9c956808d14e5041e0e68003038a509c1778aab14c2170c06640f185de00dc05881068147000c047c2ef038a0c3202fc05f000604b4047815900060bbc10385c10eae4b6c12a928e811f0714051405f80be000c009808f038a1a349fb81a8811f017c00185c10eae023c07888f317e503c607780f1085e000c0e294270b821d5c00984370b560bbc21092db251e087437d91e5260e1a840b08023003e0d940668cd518d20b541e18c330a92382a066c42f002610dc2d582ef038a16844bd806d106e09e4134408f838a509c177801314c22aac21785a10be609e4036405f8006023c02f84cb1555023e001829f0996000e001854b00ea023c009812d1b7a04f406684f90fd6204c3f28fc9085204944448158824b16ac3a686a90fde283c092413d868e4d0c57f40cd8026000c6de808f0a9601d40668109868e2bfa066c013000636f4047854b068e1974451408f819a11dc047408d8df6013413c808d0e121cc439783b70ca24b5a046c279086e0ed41d8808d076e0a5c12882ca811f023c2a580cd28b22b8c95f85ab00ea081c0098b2924823dd40ad88371216452c3ec408f8a960334a2c8003025a2b8c03a8b1b00261b1c183815901fe023a071d333002503362a580cd165e152c03a8b250b56000c09680e315da3984117816102b2126459e40e38a96004c0018dbd16164b241a18afa81b308cc57040cd800613f42a580cd01b208bc09e40d98a96004c0018dbd00260d441a5854125922bba066c00309fa1c72062c2330025000e96080030a96019a047cf011651000e00181cd011d025e2dd9023024e055a001c3690842004c18385c1011e0fd4119929301e2088c08d91f711e61d5c26e860d096a01347b485891ede40dc85c8e5f1d0e08dc125815100063b0a047c369002608cc047801b035228ec3658a2d0b42428c217933b01171aa407e808a811f152c51d81471459015e1e191748037001c1fa86328027004ca2c808e802703340628097011e015c00d801301b2145410940cd818a025c08440c5811e0314a2c80570036038c096863303c903161028097803611dc047c01b0b7e16ac0628165012e015c00d80130412023c0a588390f3e46947f480cc8297015c4bd81d70b95033602b808f0036004c5c0856f02d625ec06688388213015c00d80131776132c5c040978036025c5498165018a16ac02b8013149246943cf8839029503666498b830852042204bc165018a16ac02b801b0026023c04b819b194a325c2148276812f059402b808f018a006c2df80130412036410c8119121a167c282809709b632846498b8308be15bc159421995222924214827081b3015c047801b00262eec43c8a4901b22df20b2c01b036e05947dd83a082cb006c06281b700be16ac02b801315223a8c3f58813029725ec54a40c58b56006c02b80c502962a4c0b28275043218ca13acfe115fa2c640c68acc84330314102c01b1fc2015c00d8013159a0ae4589416580362a4c02b8fe11465052e0628165029507967f08afd068e2c3a0b2c12d00ae066c58c81650a7d066e02b808f0b5613f42e588390f3e0d4c0cd416580ae006c0098ca505722e1a0a5c0570036004c0718ab50409038e02b801b01c60fd408c80971629038e02b853f1465031602b801b01c62c640db801b01c6017c1c240578296516400d8057029606dc06285ab02ca15ec10041658036015c0a581b70b7e07140098209106e20e47e4879f102e23448d28787055e2eac0b5859f0a0a3c720a5c0c5025a052c00d821300ae0314096814b0b56006c00981650402158c1704165906e20e44218fc90f3e1fb446891a51d462e720a5c01b08ee052a0abc4ed0e4212042cf844d0a12055a0a5c0c51f760e8a062c0c528b2015c21685ab0036004c0a58165061e1aa44d3887b1102220c3cf88130fda46944bd8ea3172d05960a580c50426006a0a5c0c508ee006a062c0570b56006c0098d2b00ae006c06281b7152646fc3188a56818b015c216801b018a052c98482da8297006c0098369156a12aa062c0570036004c02f80c506d2132c083405782ca51640f280570296006c00984b9114a168c2a741e59fc2006a02bc1650296006c0098a9300ae28ac20591bf06d21bdc10a879d1f92) (ReplayFast.packedGroup 6 0x4c0038173178e10345f48f1b10721e7c68d8be6805f00bc0138007004a004c02d856f0af2017a02dc02f0036168c1ba402f8036168c0138849000e04b40128013198a05cc630857b02a9009e00383f5004a2c94570800707ea009400d85a30b5604b4009830702e62bfc06b81550b9613dc58e84530e69006e0128003000e004c00d8b93006e13ac5c7401b804a000c003801300362e242198415004e25a45c78f91074a1112013c003004a001c1fa8acf0af62d2c0138b8f00060094217851d0541009e003802500060fd42808ace803700940018013000e05cc2634007800e038c0134007804e006c02d802f004a001c031806704c6000c041801280cf16ac01285631e364be441b8fc909e9018e0848b1a80b7006c2d18007004e009400986330482168c58d88491fd60a32017c01b000e0094033832b1539006e0128003171200940018a4b00360d1c5b6401b804a000c0038acf004e004c3198feb0a01001e02d85a3003604fc0098007004e19bc067805b0b4600bc00d405b800e517c0018025171210a400d851d050d00be4818286804f16ac012805b004e00bc5508cc1031a09cc62f402f804a15bc2ab801b0c662c94033818d15fd009e02d8025000600bc031806d018a06242e081cb17ce2f1c48b80270b1101b60318003005e062402d85a30b56172441b8025109218cc03692f918be318448b85c1073501b60128013060e035c5404063805e016c2d185ab004a004c592806709fa06341a98aff163633fc06c402f8026001c013802f004a016c2d185ab0b92006c41c879f0006004c72e847114be2fb41a9877c80b700940018b8d1726016c0318003004a004c03693f7169501b600180250b42292c27e802716da0d1c5c485ab0b9620f440488390f3e20dc00987df0fb2140c23792c903022d72031c02500062b3c2d58b8d0b42292c5c984fd0b9620dc7e68b8f0ef203145a5405b804a000c5c68013000600942d08a4b172613f400d8e5d04922d2a012c025011a022c009933300b600942d580630c6601b404785ab00261704365865d06da4bf40c693f70f3a1f7c38d408f83523a040c6920e8117022c012808d87ea004c2e08f6908a60db2045c05b00da0094a1386cb1ed21dfc984943c80b7016c012406d80c6006c01280030c09018e2b0802480b7158400d4025804a004c183812d0b56016c10185a30816172441b88390f3e159c8d0925902da058c03191a5156a0fd457340639f9a044202dc08b002600940b983f5000617040c480a300b65164031806d12d213042c48e8e80db16ac001801306122d445a38b570b9205ac20483c30e0220e416a87d3011a2d12031c05b00260094a2c80a3000605cc964806306ea16841578b73068a2d8a031cb75175e0d145b2405b8146022c2d580250006004c02d8969173210a4031405b8146000c01283f50312022c036802507ea000c184805b169901b62d5842f00c616ac1e1806d0806023c231406d885e000c0098b970eee085c066806d1a9a3a2c1f683f9073d018e0018ba700c62e62051c0250116004c99880110006157a045c02507ea000c56a85ab004a0fd400185a1141e016c41d8ad10ece1054a2c8adb0e02149c9148ac881071afc11440258b56000c045801b0c66020c012805b0b420aac8df408f84ca4e12041c6330036000c2d185c910721e7c8d2925923421bdc97c8b04804b022c00d85ab000600942d08777237e2b54a2c8201106e20e441d8fc9102e1e5c3b38082804b022c2d585c9106e20e441d8fc9102e1e5c3b38025011e51640518083800618cc2d5801301062e9c5b98bab06a22d8c96481cf037e08ea041c63302d609642d5800300260f0c1dc870103620dac0ee81e10e6218b40c880832022073c1a58b58814718cc00d80a8811f16ac2e4883b0f2e20e43cf801b0006004c1318ad12612085c28b8259085e01b413c8b5e804b20e43cf808b0c66006c2d5800300260d8c51586f7148e51642048a5714a220ec3b388390fa6009439e83c3011b0e24058408b9e02022a02dc4290806000c0098e3500b6411c38483b70776043445a408b8b56022c0468bbb057228ec59492f9011e2c12046c003011616ac04694590146168415791bf15aa249427e8201106e20f441d8fc9103e20243cb87670b260f0c1d3881b0e1e07e429586fd0dfe1ab4355853100ca139423a40a3811e516400181890b56172441c88170146148c00185c10b1203c45b9834b175503c6054816b1d1d02a62d580030b8a0d2c56540a39456294439e938c811f105400982d7245247f2046c00300261ddc568823309e1022e29185ab0006004c003802f083e0b5c35387770b9220e43cf808b1f8e159a045c5ab0006004c291802f0eee172441c879f035a001c1838b9708e61b1c7f580ff0a2d00be20a800705ae3ff435393071a3e00bc89c85130e0d017e2298cb680074b04062808f0026000c045888b00be0bbc051808d0151028e001808b00be0bbc046945917c50236045800300264cc4046408f8026000c045888b00be0bbc2d58a5f28b22a744198aa1085e004c2d0856f07ae25ea045c00305de07140458fbb0b56023c188805f00060bbc2b180a3106e3f3475d80a9868e2f1a047c00305de017c7dd801314be2a8454085a10ade02a2045c00301160bbc0e2830d0026000c6de85ab02b2))) (q (ReplayFast.packedGroup 6 0xa1e0018dd484ef000c575427580062c22139c003116109b60018a9884d3000c62b426580062c5a12fc00309fd09660018a2284ab000c562425180062aba127c00319bd09360018c028497000c59d42498006328a120c00319c508ee0018bac8473000c677423780062ff2117c00316a908a60018bea8447000c5fa42198006302a109c00314d108160018b2c8403000c66641f98006318a0f7c003154907960018b2283bf000c66141d7800632ca0e8c003198d07360018b3e8397000c5a141c980062b620e1c003166906be0018a8a835b000c5e8419b8006320a0ccc00318f506360018af88303000c617417d800630920bdc003183105de0018b7682eb000c5cd416d80062e8a0b2c0031721058e0018ba882bf000c52a41578006310a0aac00316cd05460018c4a8297000c53d4147800630fa09fc003147d04f60018b848267000c65541258006325208bc003176104460018cec821b000c673410980062ada083c003197103fe0018c9c81e310344c84083810632d407f810701de31942028b251c0203c46624107998232d45c984271bd2020c59240ff996a2a9c19d8c8d069a0d1c61893c318c903c60018b25085e33041e389f71726331c2da8824810733040418cc50006495c6634083885e498c0788cb511021eb475d8b2501062a9c5c985a51f7903c665a842f24c622043d68ebb164a148c960802281cb16cc14c40e39fce006a06cc339066a2ac206bc61b0ce5033612b84171ff20b6431b40a9a162381a04cc0030131008e0018099019a008c06b83bd250e0d2405440d781ae0d2466240d7a0aa16141cb40cd80060264059d24f01660d2401140b380463c04214870f24c622043d680b3250e2fb2059c5af08520b941828227065e03f40c89287049e235c6464023a3ee008a054cbaf0ee633aa011c02318c2000c04c84290e1e16bc931887d110240643d68c5f0a0e156c1b8852d032211bc7ca85b714422f1a011c0030806026492780230b6602a402681710b4a12c410a40b18006415404c4023979e16bc01140a99e0231e2026c3ef16e9008e5e783ef1799006e008815924ae006c011804d25b64c1c9f88524809b006c0268d250dc21d5a026c01b0046107439b81bd225a136a011c01b083a108400881590b06013496d930723ca008a026c01102b2160c00d841d0eae1b8432f8fb91a4a007c28486ed21a1006e95f801b03de07cc058804f1f760f54066401b9f76013400d8fbb009a02a2011c0230cee1c1a058c01102b2160c95f80d71f760134008815901b202cc00dc08f003602c476340d98b06081c0ff854509a5035e0f793e68037037c00d40cd81ae033406c40df8006378a00dc00300362a2a06cc00318ea0d1c55b40d780062abc6698ccd19fa30da066c1330386033425284a11f2503362568f46818b000c659870119a502c60018c6d246e32ca054c08d04f20b22046c08d0006377a051c00327f5027e0018c6d270e2aba047c003047a32cc1e08c36811b000c5578a8b065e2a62033c003154a0ef45574055800637da008c06700aa00440bd88da80cf0044033809f0107019c7dd808f05d2028c026900d010602341a3834d181d028e0418aa706922a02047c0830022037c5f1806723d23eec29192bf201a0ba40268caf02ee32d42ad870f089a349c43e8767011a30a432b8733011d020e041801100ce027e730817702fa10cc3aa9461253221042ed408380ce0ba4041408b8dea1af438c40839e02019c927808b17ee020c66a408b80aa019c927808b17e22f2495f900d009a1c042ad8161011a0b545dc408b80aa019c0458083069631a2041c7010ab6403495f8177037a0044291844d011e16c4041408f886e49cc0d783f906ca45dc193408d8022148c8c983d5089a027493981af0b9e0742045c5b115561c3c21792bf037a4034380855b02ee22fc94f8aa9076e03942c2817480ab004402a8283086e0b5c093832081070edc03a40678006019c7158cb30006019c5528083068e318a041c0111116000c0338aa50022020c0018cc7082640241a88c2e8107000c03390e91549019e715806680eb1c3c217929e80db11ec11c40679e02000c0088aaf21d24afc0de81771109018e13c93b0802710a443f401180c6004c80692bf02ee081c29192870021018e927801280bf000c72d40138006004c02f830100b62a6202fcfe100263f9c0018aa507b22faa02dc00304bd00de0018abc805f000c6694029800632fa013c0031fce32ca009cfe10025009600190e880370d0453d40139e02004c1268013003639840bb90170a46081c008401b8026000c8f48e6102ee405c072801902c23eec1b4804d003632ac5ef8ca318ae1c3c2ad870125d622fc16a887d193a30941e98767013e09f4840872e8037000c7dd801b14d20cfc605401b87b2000c56283331515004e25182e900063eec99c8aae802316dc2cf88c10c71001e1d3886710d23f243e9928d0e95000e00180750052112400940038006516400380030026004400d8025004e25a401b832b1961009e0098025000e000c01b801107ea25a459040118026000c003802507ea006c01b84eb17d22c840e48cb08007000c00380110025000e012802f17da009c02d801b000e0fd401280030026170408d84530b762f9c0c48be50eb213bc0b484f721ca3a9202dc01b004a) (q (ReplayFast.packedGroup 6 0x75a121c169005108ae12880370456057c0b881ee846b468401b422b804e057c717803684430a1c128826d066a052a0ecc6a103b107fe72b912c83ef130c33941ed8a6e511a011c02319c9065e9368fdf0e8905162688dfe81670f140094023825a02cc0a280bf0045051605985b1084e101c0cb870f24c64cc4009830510f6220459e83b7078a03f43cf87ad188a4e64056819103ee43ec0a24197813202cc2d88179884e1c3c087830508de03f484640b38132065c92780b2822b0a84931410f8ab6141c15840b3a58202642918197016630145ab85070ab6169421485af0e1e498c43e841b203214b4237819f0df616dc277835f023604540878be102f20cd41c983db1785067e214926310fa40641b8855b0b5e141c387852d00ca1d9c43d881710ee4a7c28c872f078a067c317848d0c95065e960819715da3c445ab4197825a065a011c09920aa155404c85b1084e008c041806108362b6c5d585070e1e498c43e901906e214b40c8846f079e0d742db91f709de09741ad40238a460da4960802315b502fe0cb8033017e03bc21e8569257e058441685af0e1e163443a843704f230146f7822b084a020a05fcb57084e02fc75d419d810605ac5d54197956a00ca0c5c41710a900ce12a803314d6060c1528a568307062c2d78255006629ac291844b156210a455f85b907de156c0c1870f24c63c44041929f10fa290437d901906be4a2c0c8823108762a6c4388335289629f20c5c03301a229aa0c1c03314d609541e3924f1481034698481a8806700cc0688a4125720952019c0331562060c52b83bd0ee62afa0c1c0d1148200cc1b4801a82ef142c0c540d1806605dc5588abf006315d40b587010776109c20185b3268637bc70587e70fd214bc3cc870d032e1f4c3b3803106f60ee430980d082ef4a8412a40c38b6a0bca019c033156210c47e08082806710bc04188b902ee295c0c18a7d078a21ac11a87e50e121c3c7e68fc90352453455f8de90b4a29046d089650d1200cc06188a91535060e0c18a8d010605dc52b8407079a119493b8a9b02c209148758abe8307020c1a08a7d08ca06720bbc08303fe0a040c180831fce29040ff842f0b6605dc0c881ec8307020c1e6818283db29f437d8fe714820f1c55f8575253e1c248cb829c830709540418fe7148205dc0c881ff0df60d7499881a9078e081c21785b30306039455c857d253e1c241d8827d04fe3f7c05b852503da14dc77741ff810652541ae8419040e08840ff8391079a29f41218fed053b0cd454d4243887a3eaa0ffc08305260bdc2328a8d033b0cbc54d41778b660f1c3e08405151a0e6455f8a9b0aea0cd4719819d14f901360ff8b4726122dcc5ba85af048607fc5a38177009a112c5b7424383fe2d1c1198b6d02ee07fc5a385b9083610e49848dbb03a20b8c7e9422b8b5e225493f412f825e49ba0ffc2ab02ee08ac0ff8a47053a0d520ffc177055607fc3a88b7884571d545b741ff853e2b2c0bb92570456090c5b88585015e2dcc155842f16ea498c43e9019053e2b2c0bb837103221d540ff8b6f079e008a121c42f02ee0a7c565925716ea498c43e90190e1e16cc2b2811b16e60acc846422b855610bc0bb829f1596495c5ba926310fa1d9c38786c7045616dc85b853910b617542ac90f30aaa2dc45b9831b0caa133438086fb1bf20edc5b6859f23ce090a115cb6b085e05dc14f8acb24ae2dd4931887d20321c3c2d982af01fa08ac5b88565031e2dcc159c46f246908ae217926311021eb42d9822b03220a7c56581770b0a02bc3b781ff16b20f4c19a8b6e855f353c0bb42aba19e05da150c82706e103962bf80e4853f0a8414f8b6f05e605da150c5b702ed0a7e14f8b6d053a2de419e8b6b08ca204214fc5b30776100c2138177116e1f049c287e50fd206443548fcd1f921d9c8a68d2701fa1c245b9829f0ea22de419e85750e022dac29393b516b10a7e0e2829f16da06249ee429f853e1c2414e8b79067a2dac3e38810853f109c1e385750b6637bc94f86fb1be22db2038c3cd00e10a769438176847f08cc109423d82e209220e3ce8b1c1a416c8a4406b8b6e423403584f2802b00548c7908c835715a41d3412784120b4a08ecd4d19f2071c6b0410b824e025604a83fd07e2014c34382fd1bc1023e19f80818662066a033c8c7005d009e013829d00ce04fc1de805b03c9019e01383b7011e019c11e8025077a0d1c0fc833b060209e421b80811f9608a2047c02700b60f140a58fe104261194136833d04aa023c19781ae811f1a7411f402784a2009c02d808e804f0944012829d040a0edc1508027010310dc13c81ab27da4ebc0858365023a4a6c2a38080804f009c0ba825100b6075c11185b30aa61e7414f42a1853a0814128802700b6075c150829d1fc20812150c12502ea09441118ddb0f521e7c14fd1a1005d009e00d8369004d0a761e383c303ae026402d825085371b2436686cf0dae3eca144c15d2929074620d8dbb087216e4104835d0bee17bc3408719292a167c0ae850f075e1b1400b83cd0511020e0e8808317da0a642258cb4853307440418bed0532493c59242998532331414d8f1117250a6e0418bed054a074214cc08326122fb214bc1c5041e4952041c08325420742001c0031bf90a3600193de847b000c11e41a58006069213dc00304f5) (ReplayFast.packedGroup 6 0x14f203bc0770046021455c8bff0676327c50187e5069a4d0c6208465053102fe011808505d202fa074c08500ee0dcc2cb8397193e0cbc63b4015a646138400a8d4e80ef0d3c011807706a629d206ec4db0c4607fa03bc077004602141a9900f06e6298a05fcfbb150901de011900f278616cc214843708ca09e403b81870fca3f347e493d1044e349c1fc916280ef0ef41a48c5c80c30d7412b8daf04c20a72011c0bf156a008c8fb8bca8047021405f8061080e008c2148a03067a1f9421f83b7069e037408d8d4f0d5240d40c8807681bb47dc628407782e64ebc609406180460d24042815f00ee01840778b0320aa021421e8581030501de0af80ef00462ad43638429257e05841e380770aaa02fc5e585b3067a382c628819101ba100c62e80e908ca3f3c141867318260e1c83440dd81de008c19e8c51085205843fe8798817f0d240114077a0aa0212011c023250e0212011c12d0852008c59b83c7017e3394083815f01de403463b80dd080a338421f87e51f9201dc5ff803125660a643548410820f008c59b84290f7902fe78880be8047021492b8022810b02640d280851e0206e2042c099034a10f4084805b0396006c0e18429116e1f947e48fcd020e08dc6ed9399229a4acc69380ff032203f43548709276a051c05e808507be38320e5c15f013206940e59342839f10f401241cb8fce1e7c8d0824e83734c241204187a6564d0c2028c5c8307319c62e8f0118e505b60b681c903ca05c4125416d851a090c0b2415f82da06e43aa8b9502be061c5c58f01174216040c1418782be061c5a7816d03721d445d28755172a0f3c0e58465067a2dfa0e5c16d03721d445d28755172a2d8433983c524f5057e0c38b4f02da06e42d98751174a1d545ca8ad3067a2dfc0af87e51f9a3f246e19399256649fc07e81910d521c249da834f16c1057e0c38b4f02da06e43a88ba50eaa2e5419e8b7f085e22dc1a7815e8373433c0b6418782da2ad42258b95149e061c3a883531749061e0b685b90bb1060e82a816c82df16bc38783c70025057e5c5846516c1041604c810880c710dc0314103801203461a88056805b016c004c02d0012034408181af082a07bc9dc846b0295040e01680090ba503460168009100100b601b802704a2057c2f587e70f3e002477d8dff04560f3c09f400981a2084c0048251084e009c0af8407087e1f947e48fcd25d6116c131400982be0344004826d245e084c3a980572592052c081813f005a0d140d7410383de0f4c90b879d046900260af80d1042600240f7875300ae16cc6b5887b0f3e08d2004c15f00121d4c0c1400982be0344109818704e61abc1859247206a1e7c0828103006e0f2c218835d03220eac1d7864d0b4a346c10a816102de054c503800922721e3c25741878796103c20681af06161e7c19c814b006e16940dc40d182be03441288407004e0444009870f05c103469db81cb006e044402b80d110f621a46b5826d030e48bc0f741878aea0f0c38085270e6212cc0a540d182be05a42d281c5102e061c0f7885701a1061e0af85a5030e1bec7f980d0830f0f2c1ae8415086a0824503939d07224e8c82681871e5636c4326930905021c6486f85f704f2356c14841cb9fc204fa0cdc341029505462d282708267055419b813c822f045c0eb840702c9045e201840b02e904462d780d081bf075c1a381f8813f037c04f410d835a06dc0264057813200cc13d87570132015c0e5810d1c56045a086c03302a208640e78083021a376c0fd87a8821b04cc0a88219039e020c08692170f3a066a040c2d723f9015e0e7810d010600cc13d83c3022202040b58057052e045a0a8c1511fc2072a0a8c203156a00cc984815084072ad401981b70049073e02d8202838f0f0c0414151822e016c041823902a20f0c0c8805b0106102c47b811082a3071c0a88117004a016c0418239039e07ec43d41cf8b5e46dc0e78132838f045c02d808302ce04b40e2810d05160efc04281c6821b0434101c0990065043601283d307a2072c0a880990066043413d41fb8f3e066e8d08110821b0444040c03300b6020c0b5803300b6020c38087570102072c2ba93250f261e543cd879f10de46841d3825b022e056408681b70fbe0862040c03300b6020c1e081fb085a066c040811683371d5c019805b0106080c20588c7203e468422a83e70f3a34b4218819a83f71d5c019805b01060f0409984330102045c101840b118e407c8d0845507ce0f8c3ce8d2d03370f4c0fd8218810300cc7dd83430335015e0a881b7043216cc02d808304b210c496481330202369418292470f521eac386870b0d62205c3cb876700ae072c812808080af06c402b83b90c0e1352016c75501320a8401682ab06a207ba016c75501320d44016900b053d00b63aa80990d0e065420a8441005a084c19c826d13463f2a155c755013207146928189051a3a4c3808351006d0a863aa80990ea6105439b83510066052c68f82d7053f0ce4136402d8132107c914814b086211140f783c30ea600cc98484550e1e00b4000842d073a00d4136429d85a249d416342818bd223720c6c28107860f040c6428183020f240f241638e02058a13fc171005d085e17f82171711067604181670339097619f83531921041e0e181070776080212ac6970f0a01ca122c3010676)))) (q (q (ReplayFast.packedGroup 6 0x6049f4815480b303141a681570e020602021c12d0086088404f803705ae016420f87371a3d0166154827a8087019402180eb01020362021c44901d6036201cc059007204b402180d901d6506a021c0590072010c032d2870425010e096804280b300e404f812d039500e604580cb025a009c291828b03ea07ac0f881c51d563a2c0a98059013a1c5c29d87151dd60094032807303423bcc3c6879120561f0c87f8edd056a3b1c01c8d82813b029c04e812d07d20ec40468055056a107c34e895f05f9032e2c3808b8116160404e85b7211a463c279408b8b0202740fa81eb1fc2032c090826e80c7018c1f4808b1a45032e09693f9024e04ac0658217250e16dc09688710a9a4fba10bc12d0256032c85883eb250e21c417d82b50b6e0ec442d83b309d9080e8c18202842b2e7419f8b7c81b304b416180d880ab015402b833f0249023e02b808f069609a2109c213069a0d441a18c6e8427084c1a583531821084e1338c388387070c1a9834d1889070e66a83511865024e04981c30ee9080e69983b0838720340e1420188060b120f1c40703c507fe99184db096e42320fec0110bae05620fdc393259a37b20f7c69f09b504160828bf1254209320efc3cd1be504160829287049904160fe824d01d647dc602835314c903660ef810514e603645484105820a0cfc60e41df9872041401940138026075a0e8d3090509073e2ee815683970884021c41f086e010a009c5af0e1e004a0e1c48704bd024e24380928047129c01140898112008a0dcc57d004506be27d8022834b1284011419b893e008a0c3c49b0045060e24a802282ef124c0114173891e008a0b5c48d00450586244802282bf12b4011414b8cb6008a0a4c6550045051e0e880fe821f10a408740cd87b6033209fc0e9113503be17480ee826f16ec12a409f825a027a08ac429022904be1e7812e81b30cdc06c411f82860a52084c12d01c5006e096801a802f005c22c4041843a010443640f9a3ba0212069c0d30b1a2f5a063ce171e3204dc73840878f062e72028c0870045001600280c70c4e1544028814d001101468ee85b7096e1752002c00509b2528c8ee882923ba031c27384b70baa0022002c051000a477425b80f909ce175207cc4e90dca0a6c02b40c78c4e1544a26812d00a234e4327807b0c4e0424063801901f237748a5850d09d2148207cc10900f6031c07c81351a6104462b68b2e8213189c2a88e06820f3c149a14105869a0d4419b8c968207052406d838281ff026401b40f58c3e41d202fc099001100d61a5835102f500a602d803507c210bc216822906024c2468e81df032216bc3878077005100d607a805b041e071402f8229082a00d43a993b903024c240ef85690e1e03fc1a181f881ff1d4c39f816d0312162498391391d4d00d602d805f04524c240ef85af24c615a4387887b10fa1e7c80c80ff060204a468e8989032200d429881f90b264b9a07fc33f00ad017e02f945901e9017e07a805b041e04b402f83012592040c0c040f580b6075c1a6818101be03d407f86bf1e6103fe02d824481eb016c0e781d681d3071410b40dd82ca3c040ba4085899e1cac011403780b6002604280ff027e002401b80f504a210a401381070df603749848158806f03d4128842901d204fc0138009042604140b080370aea382c0c88109086e0444324808c822303d41098105027e002404280370aea0944214802701d205847058191021210dc136833d00ae403499881590df60e2c3828703253e3bbc050870921ca1be4974410981ea094421480e9004e021408386fb0716111c94f4107801203d40428419205e4b6a082d2bf001103fe7f3800881eb48bc04240e98b6603a2042c0091f76021206ec5af0e1e15a494f4085810a09440f78009003604fc1dd840301ba03d40d48e29047d03d6042825103de002400d813f0776100c21480dd087e1f947e48fcd035e4c241098d27256645343d987090d5203f49da819a81bb03740d740e98222084a06ec08504a20cbc1364085810a516402b408583de00dc38080dd027e15d40b58009036e084c07481af01ea4ad443e87670a4e021207ac00904da0b5c34c40e98862002416a828f02950376715800880eb16c403a40858582052a03bc8911a35001e1e185690e1e16bc003402381d2008c100808500ee429c5f7408581d2008c100807717de493c2c580e9004601dc9848bee80ef03a401180ff199601dc0af80f5155233242d28201010a333c8d78c8f14061e74973877118ce0b5c3538ffd0f5e037207fc0e9004603fa07ac0e900462ad45f7820101ea2c9c92b8ccb01ff03fc2aa8cc90a0e1c3c2d9802301d20804975830510fa03f480c852d08de423207fc02301d2415410040f581d2008c55a8bef040201dc0af91f71406319c47a8cc881d34a84a2c810500ae105491480e880ef01dc07a92b900ee03d482a858b0b6a10c42098d3b1cc2081c24587211ec605dc2a183cb288503d603b92930212041c02b81b7046e46bc07f92c901e9041ea2c807681eb0424074c351028d01de465802301d2333c100820709160a945f785b71552038c59391af2662323c665804f0e4201da074c02305d2080205fc11f27e502163a8928880ef136c26e85090d4203d423c81d8804703a40428023017e01dc077c0eb0d3637843a893d50b6e) (q (ReplayFast.packedGroup 6 0x10a41e38009150e27dc152804c8053004c0d492890011009e2ba83c7020e0524018401b802606a406180088027004c541801b150220043aa80088027004c54080090b5e009c52d8179150d009e004924f092e28c4788804c8027004c0138a308027100c00480130842074c7008a5a804f006c07180128037006c51892b90011006e1e1856900360024225807514b5006e1788008802701344638a86801b1d540714003801a00dc00d800303ca009c00481d700524c2413180130146222c122401b8086003400d83a90019010e0e8800c8037010c170400380060022006c037003600240138003022e00340b681891d160f7c0478429012e041413b81510451025e4678210811f075c0178223234216cc3ce8fcd071a3694092401b8d36006a046c08721e5022e77f8e1302e63c2a044ce0f03063bf2043c6150c32136a015d47507bd008e01580231c1e066c70b402382be3c0c0d2802280b31b0c23f4049830e384a01ac407080a0132015c0231c25006604380191e0605847874019833605dc77e400d81320034004805b003208bc98480dd047500660068009003201340ba833b027a4f0c1a68154803302640068175068e0022006c00d045e0264a2c800900ae00648d7805902790066a2c809901a20022006c099003200240aa8351026600347f5805680333f840e4930904760f4401a813d0252347413c8fc522ae224c0dd81b5064a1c240b282dd00321aa401585af0ca21d1c43e856907860df201ad3a9261208ec2d78fe103921d4c02b8d6b10fa1d9c07f816502c606aa00dc00901fe4a3c7dd8089006a1d4c01380490036028c214843f0fca3f241a3817f0359006e004801b040a088c998809704c500d6415805701123eec004834b00ae083c004810d259200d2044c0091f764a3c0478753011900a60148164810f3c2c77f816b1e3100b69508099254200b40e6803703ca092c4638fbb039100b695080992542073413a802d036e09dc2d8824b0012156c07f81e50e024bac03a8881031a1eb46d292c904c900b6950824b001207340e480d511be00b40f24067810e2cbc02b808b15b6019c58586a71ffa136c27086fb009602241128597167a16940cf8b41037e34242bf82ac8113015c0338b0b0d4e1384067808b15b6021c5978aed14061e7404e948a80cf015c0438b2f013e00cc0338aed14061f94044832f1631019e2db8209046604640338860813f021c1a38b2e813b169459e408b810e2cbc9608fbb0ad5022604388b3165d021e043875500ad021e867805680e70d743e3827908a24e7405590831fa1019e279848b20aa14e4848406389ba345483a814e80c31f3416b86a7083e0c6409d4055822215b451b834b160101261099287013d00e6048848b031e143406d40038072000ca2f8fe100ae023c1a58035259206b201cd45900050036026834302a9000e09680370072006c1228003001a09fc0ba400d800604b401b801b0072091419d823d0279000e01c828707aa3f840968037003600347ec808d00aa012419d813d0006107c34e802720a239a409881e2809304b411181250202107c34e8fd907aa009c8288e68807304b40138fe1006e006c08b80490072088c01780c503ae46840b8879d0f421f541bd8247004a0c0c1c6809e80730124096803700720d340e7818080730d4c02b8347009204b401b800d1fb2464c01c80df0bba066201cc2d700721f32024c12d006e006c006817506a60d1c1a68057009a055416b88931fb20c6401cc41f0d3a04ea006c12d001a16142c180110072098c01b80dd001a16140968583002200e41318037022e009c009800d0b0a04b42c180110072098c024804306a60d3402b88c71b92055a024c12d006e0914021833b027a231c124404380ce05d201cc12d001a160c008858528be5164096827b00ae11541a58199009a00b446381f8801b003401c945f0086018402b803507ba01240d9912480c35164006405982aa4b24117404980ae023c13c80348087161c01cd2b900190046008815880473c640118efe801b01642c0804300720f54039804300c2016408480391fc2018c024808900b200e4021806100c63f84024812d1c0e003480281ee809319941ea8279058e0124075826a80930124a2640638cc20f54096858102123f84043808900c61f1c13c81e722720b1c429866911250226096944d250a381a043c12d132e1124066827d015101860218039010e0f6c04480610741021e01c804300b20424096858104c6021c044c3d504f24c6c06b863f0c7a086a043c08706a60222043c083010e231c3b08cd481130cfc12e8c85118e0852039c2cf05a234cc07c4059808600e4096802707aa4a9a021c039025a010c02c80731c320f3c706808928361c7c39480011c2e232473d4089883604ba039c059079e01640968109008600e4a268e0726e64304039869f105e477426d4073828219cc78f40658296385a02cc0590212160402180390aaa019403980891c3101ce0398065025a098c04e808b01d602741a981c31bce2da204ecc331bce2d7a032c06500e602743808c32813b022c07587010385022e1a3804d0bba3052039cc2906a60d1c04180eb181d01961a68351068601943808c5b01d6020a032c343069a070c0758c6880b304b401380370036010c01c80591c323bdc04481f302ae) (ReplayFast.packedGroup 6 0x20400a808705020014005801b08f612fc25b8719227213742fb807b1ffa018c0918079008e361467c811d012501661518015010e06a408a801f81020054066801f035200bc0058a3715560c4c530843908863f4c0c8812900bd007e05480a30102005401980cd02922aac0048a3700b21c8400f84db09c2013c8de9099149a05a4748401f8146005439b86910d421a9c1ca801f090202cc06d8870816b095c45e40b181021532039c3cd00e502be1b08106807300e405540438146010a056c55d0219029e2d7810e814b039c5d740a181462f0a04dc0a316d102660518c3880f7082c03d4097814619ca001c0150006035a024c3bb0401006602490750031025620d81df1b75023e99880e6804b021c05980850c7a136c04281370049023600a8aab14763c445284063840e0a04091405f802a2a443088aaa80af0d7402f83a9041241342cf815d212217a4a28404b809603b2026c42f0189008e283855d0a35005601180810136005402b806301c2013425b847b09b6076403dc50d01950136040802300ae01340a6811b0136018c0708059002a02cc03d8467011a1aec35b80a10246108a046c0810046015c031805901e6026c070804d029a046c059807b09b22ad435480fd0132491c069407b89b6133c39b8d470cfe3d141b3821e809b0134011c02f004603fa03ac021005d00b6504802c808f011c8d580fa8083117c26e400f801e00fc020405b854e0dfa010c00b0b15001614580810042016c8898005096e015a002c0270042016c002808100ae0a2c03a858b23ba33ec29b407580de023a02dc02101020a2c26e805b00de00fc03a84bf00ad01d605d80230171016e02d8005051601d42b9405b8516136c01080810c8218548d9805680430a2c05980270042136c7a2802a80430a2c04f80b3005e008436f81f6804300bc055828b004e016c002802080b7061407a84e0805702ac26e818501090016145808d00f6001400ac20b014a038404a40058102015c145808d000a35b425b853700290016040805900b60a2c046864f09b607641458081011a01ec04b80570016136c343819501960f7c060808b00b2001437787390055025e145808d012e444c1458097011a193c26d8615236600ba04bc28b000a023403d90cd011e137401f8097016a00ec05c4097811a01ec04784dd007e008c01784bf0175023e06e84bb008a008c05d4005811a001403a408d81563b2c059407589b60a4c26e4027801600ba011c0b1001701d400580118146039407580b28017009c03a8011011e01240118081001636140af8cf8804f01d4008808f1b1601240888022803702ac0598eb510b6042c065401183d6004200acd3301560c74059401180362824071809f00ea023c008808d004e01143e880f5015600547ac408d80ea023c0468108804f01d400c8075011e006c04f806f231e009c0538a0901c6025c04e84dd02264302013c06f00ea006c05c803f09b9006e01780af011e07d410180af005e028c0568673003500467ca886100be08c41f580090186004408b811f004e137208bc05f0227030c2cb4043808603ac01141118102002a077c64101460092073d2c102b1022e0ad92cd2132011c26e4089822602ca034c069009302ac05980891e32012481340438086022a034c09f011a02ca00ac06909c20054073826f21610226044818302be3c3a005c0ef0b3e49b4007800b03d90436283816911561694a5c4109810207540594107a73a07ea044ce1702ee3842021c08902c2010a00dc01b0031010e0d28e108037006c02140ff8036162a07cc4db0a6e03be27080cb009644b42f485e5090a143a075c6410049039631e802481bf16bc8168d2724fe2f5a06ec04500de12ec05c40d998de03545ce400d841a167a001c00d0005035e0fe8002807300e400140d183fe000a066d2a10005005600a80028197122c00140c581ca000a035c06b000500ee01d80028187156400140bf86e6000a059c18f000502ae84680028153395c00140a3a50e000a04fd0cf000502766a78002813334d400140978ba2000a047c5810005021e2bf8002810316dc00140758b0a000a02fc5b90005016e3aa800280b3176400140578baa000a017d0550005006e001802f0006395c26e84e1003649b2026c4c5097e000c26e81432119010e00187d1211a050c03140378d42144201ac00314c203bc19f8bf6804b021c33540038006017a00dc0450035000e0129459004a04b40014025804a015c20a805b06a20d2c19f922902fa02040bd402f8b6e069c2f840298052324401780eb19aa47dc19f8aaa805308cc08291f7155600bc0758cd5235e32440148b29085e4cc466880e52786052402882f4805300d43d68881005100d601780eb23ee2aac66a91af1922453407e8449005e16dc20f908d1ffa1a9c26d84e100964f340cb80318dde11f485d4029a5d63344004d257141202640044027808a065a004c0090006009200dc04b029d004e00981a900362a0c01480271462038c0268035150e00242ee8a81006229fc19e8751006500c69848a5b0b6611943448a6d0e1202ca013c0290062296c00d8a83078e00243a88033067a29fc214801303522a1c4fb804d08422a1c00481c5257e02fc72b803715021c040134037837a07042108207086e0d7409a844f220e0162018c01b1506))) (q (ReplayFast.packedGroup 6 0x2604f81c50152040422183a500120d74a488443005e02a420d805708d21f2c129873709bd00260548209083610e422194910012425408a81470d4e0b8a007cf7b0f250036006800307523eec088400d8752000c103803517ae006c01b89ff00ba0fec01c807b010201b2002c023002e01f400981010ad2001400783c302ce231c0f087950f3e03c40444005802e004c0808005041e071420d844f005a082400f803b001a005402080ac802b31a426e833301fe011401c8c90801b00fc0718015017e007400680c901da4a9428783ff01a602bc15f9428803f03140678013020200140168c1f18d200ac0c8801f1a3a313a007c00f019e031460f8c5a801f000c00b800f007e2f8c03e8013020215a41078caf01d222ac3d087971032076c1bf81910df621847fe80d4801f000c5f18209002e003c00981010ad2083c0e280cb09ba022c26280e91c8d008e0098f110201005e0098101006605bc01980130202005c7fe86fb00b600a200bc033004a004c0808569002e16940b485071a361e743d0881f1032008c22f808508de16bc0f44017802e0012019c407006600ee3538c1f019e136c009810108be02b40144033801e1034203840b08020f8401680130202001462d860b1822524400481471ea20b8c070402d800604140018005002604042b48169118e00845f1870f005606440168d1b0f3a1e847e4879701be03ec0388bb8805b000c0098101118e00140108be306ba106c0b485a507c21034305887717922ee437d80b480571c3c2d78ff100ee40641f092c2804b004c0808f11001e009425e802e804b003c002802f0986000c05580b309b61a9c09c8129004a2f2200bc021004a31a2009c0a9001f005c002c003001e004c04180bb0b4a05a401587950f3e357c68d806307c23ff437d8877000a040401680988057004c00780bb00561e8430788aa8057000c00980bb02d215d407d8099001e020c2d288190056062c080802d84ae082420f843906ba06fc43280951fca227a015c00310321f5400980bb02d215d400782e5023e018c0f081dd0816407c4638701036201fc1ac837b034646a40874013801e051478880930152165a007c00f028a030c05c400f8006020c05d805f081a003c4de81911a3a0432007c0bb02d215d4107801311561e843cb80fb01321e7440f8fc9076e047c1ae800f02020dc48db81911a4601e2007c0030106390c13c810c801301cc68e4003801e002401d800f000603347dd80548037006c03a400f801e00ac99880cd020100ae0268009802e0022007c009001e013400bc0110031003e00b8009005a00bc005802115a1002600b800f00ce28240018009020200ac01980c1242100ae50480090202000c01e8f0100c61194085809a801f005c0e2800f008601240268051122600aa024d3310119010e02193310201010e01e8427038a02a40dc8051014a0124031811300661194015c02b0135003e007803b8152023a007c1c50076003c05b811d00de02aa01dc04f008500ae05e809700c900660a481191e31005e00b820f005601d401788ef001600ec021806901de120c29b801919f2361402580dc8077046c27080f509b900ae00b820f00a600bc01d84c5099212fc26e80ab00560fcc06a405381460894107805300d603940794053813e028c39c8687006e02440178087097a02ac0598317063e036c029807b01620ffa048c09f014600dc048809d23c603f490881068123036c03d8091099e13a4075409188d2136404880e08147083c068802e802f005c04f4019815600bc02180e1018e13640a480a301f1005e00285b30d4e107c7fe84db09c2188c07b8597009a041c387933125d6484443e80fd01824064055809d003211bc23e80d7065a1a3c2488c21002e2c4a051ccf900a2019a044c02918d101764ff8207007211f402e4081806e032c08181d908f6143c01c80e6808f02040444015802a011a006c0810019004e05180d9002500d600a803480cf028c03340d1802a034208fc0a3038d03c6078801280ab005405180548207028c081411d802a51ba08dc0150a6904660d78012818f031c009405180a2004a08bc0a303390456040828880d7028c03541138676004a088c0a3045a004a087c1930025043605183a10025042e1a680128213028c3718012820f005422a4101802a098a07fc01505d903ee992801281e7513400940ed81020d7a075ce070025039e00a93f881cb005494240e3802a4d9a070ce0300250376886801281af028c29c40d5802a4302069c0810ddd02de00a80b6817b005405e40c581aa004a061c34700250306080801280ff01fc00940bf802a03ea05dc0a319a902e60518c7c814b028c5d54093814633aa046c0a30149020e0518bf680f3028c64b40638146020a02fc0a318dd01660518bd2807b028c5ce403381462e1a018c0a316ad00961a5801280430d4c009401f867e004a00dc0a9040e006c0174013802600ba00cc08109e613bc01880da8027005400580130032007c04381a914764cc4082401f8146005400f80130066165c1a48a86803300541d480130016007c21e8019010e02340d440198042028c05f82090a6e02cc07290b70031006e85785371ec6142400a80210016013c0de946f0049004e0518015003e006c2cb8013069200ca00dc015010e06a401e80590146) (q (ReplayFast.packedGroup 3 0x1c004803701964c243798eb50e3217bc02340078412000e0018005819a002405480068007001400180cd0016009c571400b8006001400586a9004e02cc004846f23c62ba4053810480170014001800b0216030c9a1802100ce028402c806304ae04246b38060801710a43a487e4801300bc0028011001600640334005819a0012003c70f0201001600680130012003c0dc8007000a0052003c1b9000e00569848100800f0a8c003400f815200bc0808555088606440028007878e003c0ee8021022d001600281c5172e2e2409f85af0e1e0f0c380800707c24a7a009c003001a00145a6802100610026004930900e9) (ReplayFast.packedGroup 0 0x6001400040038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38673 : (runProg 6 (evenMask 217) (s38673,get4 s38673 0) p38673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4567,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R Z5292 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2521 113),(R Z6710 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z148,Z3885,Z148,Z148⟩,⟨Z972,Z4800,Z972,Z972⟩,⟨(R u103 Z1808 103),Z5495,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2714 113),Z7088,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z308,Z4123,Z308,Z308⟩,⟨(R Z1145 u88 88),Z4955,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5990,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u60 Z2962 60),(R (R Z7446 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,Z4298,Z499,Z499⟩,⟨Z1344,(R Z5108 u106 106),Z1344,Z1344⟩,⟨Z2275,(R (R Z6313 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3382,Z7712,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4680,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5333 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2555 113),Z6811,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z177,Z4007,Z177,Z177⟩,⟨(R u24 Z1001 24),(R Z4831 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1831,(R Z5566 u106 106),Z1831,Z1831⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7224,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u103 Z342 103),Z4151,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1195 u88 88),Z4985,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2162,Z6062,Z2162,Z2162⟩,⟨(R u60 Z3060 60),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z536 u27 27),Z4350,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1394 91),Z5151,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2330 45),Z6378,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3454,(R (R Z7775 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4747,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,Z5378,Z1639,Z1639⟩,⟨(R u113 Z2604 113),(R Z6868 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z194,Z4050,Z194,Z194⟩,⟨Z1030,Z4889,Z1030,Z1030⟩,⟨Z1854,(R Z5634 u106 106),Z1854,Z1854⟩,⟨(R u103 Z2829 103),Z7316,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z372 24),Z4196,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1212 24),Z5043,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u91 Z558 91),Z4398,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u60 Z1428 60),Z5203,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2435,(R Z6502 u104 104),Z2435,Z2435⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z4773,Z927,Z927⟩,⟨(R Z1734 u38 38),Z5437,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2661,Z7039,Z2661,Z2661⟩⟩,⟨⟨(R u102 Z277 102),Z4079,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1088 93),Z4924,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R Z5770 u106 106),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110)⟩,⟨Z2877,(R (R Z7416 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z459,Z4234,Z459,Z459⟩,⟨(R u93 Z1287 93),Z5078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2248 60),(R (R Z6234 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3321,Z7534,Z3321,Z3321⟩⟩,⟨⟨(R Z591 u16 16),Z4515,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1468 29),Z5231,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2495 49),Z6586,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4576,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5299,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z160,Z3980,Z160,Z160⟩,⟨Z985,Z4807,Z985,Z985⟩,⟨Z1819,Z5515,Z1819,Z1819⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R Z7188 u16 16) u80 80),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R Z323 u39 39),Z4128,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1151 24),Z4961,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2121 109),Z6006,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u106 106),Z4318,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1348,Z5116,Z1348,Z1348⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6322 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3417,Z7738,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨(R Z748 u16 16),Z4696,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5341,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2575,Z6833,Z2575,Z2575⟩⟩,⟨⟨Z182,(R Z4023 u106 106),Z182,Z182⟩,⟨Z1005,Z4849,Z1005,Z1005⟩,⟨Z1835,Z5573,Z1835,Z1835⟩,⟨Z2787,(R (R Z7293 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),(R Z4163 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1199 u88 88),(R Z5005 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,Z6078,Z2199,Z2199⟩,⟨(R u60 Z3067 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z543,Z4355,Z543,Z543⟩,⟨(R u91 Z1406 91),(R Z5173 u106 106),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2383 45),(R Z6398 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R Z7799 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z4754,Z894,Z894⟩,⟨(R Z1655 u80 80),Z5404,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),Z6918,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1037 u88 88),Z4905,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1864,(R Z5710 u106 106),Z1864,Z1864⟩,⟨(R u24 Z2844 24),(R (R Z7401 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4211,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1216 24),Z5059,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2236,(R Z6166 u64 64),Z2236,Z2236⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7495,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4403,Z568,Z568⟩,⟨(R u60 Z1433 60),Z5211,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6522,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,Z4779,Z933,Z933⟩,⟨(R u102 Z1751 102),(R Z5457 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2673,(R (R Z7071 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z284,(R Z4095 u106 106),Z284,Z284⟩,⟨(R u24 Z1107 24),Z4931,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2022 103),(R Z5838 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z472,Z4240,Z472,Z472⟩,⟨Z1307,Z5084,Z1307,Z1307⟩,⟨(R u60 Z2252 60),Z6258,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3335,Z7546,Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4528 u106 106),Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),Z5241,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2508 113),(R Z6602 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z692 u16 16),(R Z4655 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z5316,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z165,Z3986,Z165,Z165⟩,⟨Z993,Z4815,Z993,Z993⟩,⟨Z1823,(R Z5535 u106 106),Z1823,Z1823⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,⟨Z1167,Z4969,Z1167,Z1167⟩,⟨Z2150,(R Z6026 u64 64),Z2150,Z2150⟩,⟨(R u63 Z3011 63),(R (R Z7458 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z512,Z4330,Z512,Z512⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨(R u45 Z2297 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3428,(R (R Z7747 u64 64) u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4736,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5348,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2579 49),Z6842,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z4029,Z186,Z186⟩,⟨Z1009,Z4855,Z1009,Z1009⟩,⟨Z1839,Z5602,Z1839,Z1839⟩,⟨(R u63 Z2802 63),(R (R Z7305 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u24 Z356 24),Z4168,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1204 24),(R Z5014 u106 106),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2212,(R Z6098 u64 64),Z2212,Z2212⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7476 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z547,Z4372,Z547,Z547⟩,⟨(R u91 Z1410 91),Z5183,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2395 45),Z6422,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R Z7808 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,(R Z4761 u106 106),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5421,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z249,Z4064,Z249,Z249⟩,⟨(R Z1041 u88 88),Z4910,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1868,(R Z5732 u106 106),Z1868,Z1868⟩,⟨Z2852,(R (R Z7405 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z406,Z4215,Z406,Z406⟩,⟨(R u24 Z1220 24),(R Z5066 u106 106),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2240,Z6182,Z2240,Z2240⟩,⟨(R u126 Z3304 126),Z7522,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z575,Z4426,Z575,Z575⟩,⟨(R u91 Z1444 91),Z5217,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2467,Z6546,Z2467,Z2467⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z958 u27 27),Z4786,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1786 u39 39),(R Z5466 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2678 u124 124),(R (R Z7076 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4101,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1128,Z4939,Z1128,Z1128⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z5954,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4264,Z478,Z478⟩,⟨Z1322,Z5092,Z1322,Z1322⟩,⟨(R u60 Z2256 60),Z6278,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3351,Z7582,Z3351,Z3351⟩⟩,⟨⟨Z606,Z4534,Z606,Z606⟩,⟨(R u93 Z1487 93),(R Z5261 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z696,(R Z4660 u106 106),Z696,Z696⟩,⟨(R u93 Z1532 93),Z5322,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z173,Z3992,Z173,Z173⟩,⟨Z997,Z4821,Z997,Z997⟩,⟨Z1827,(R Z5544 u106 106),Z1827,Z1827⟩,⟨Z2773,Z7208,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z335 103),Z4146,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1191,Z4975,Z1191,Z1191⟩,⟨Z2157,(R (R Z6042 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R Z4343 u106 106),Z519,Z519⟩,⟨Z1359,Z5142,Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z6358,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,(R Z7753 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4741,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5369,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2590 49),(R Z6856 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z190,Z4033,Z190,Z190⟩,⟨Z1023,Z4864,Z1023,Z1023⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨Z2817,Z7310,Z2817,Z2817⟩⟩,⟨⟨(R u24 Z363 24),Z4174,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1208 24),(R Z5036 u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2222,Z6118,Z2222,Z2222⟩,⟨(R u126 Z3199 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u91 Z554 91),Z4380,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1424,Z5197,Z1424,Z1424⟩,⟨(R u109 Z2412 109),Z6442,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z921,Z4768,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5427,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R (R Z6944 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z268,Z4070,Z268,Z268⟩,⟨(R u93 Z1076 93),Z4916,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1969 102),Z5739,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2861 u64 64),(R (R Z7409 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4228 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1260 29),Z5073,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2244,(R Z6202 u104 104),Z2244,Z2244⟩,⟨Z3317,Z7528,Z3317,Z3317⟩⟩,⟨⟨Z585,Z4450,Z585,Z585⟩,⟨Z1451,Z5225,Z1451,Z1451⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R Z6566 u64 64),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z967 91),Z4793,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 Z1796 103),(R Z5488 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2687 49),Z7082,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4106,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1141,Z4947,Z1141,Z1141⟩,⟨Z2048,(R (R Z5970 u16 16) u80 80),Z2048,Z2048⟩,⟨(R Z2942 u125 125),(R (R Z7442 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z488,Z4292,Z488,Z488⟩,⟨Z1330,Z5098,Z1330,Z1330⟩,⟨Z2260,(R (R Z6298 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3359,(R Z7622 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z613 u80 80),Z4539,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5270 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z6666,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4568,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5293 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z152,Z3886,Z152,Z152⟩,⟨(R u91 Z979 91),Z4802,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 Z1809 103),Z5499,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2720 113),Z7089,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z4124,Z314,Z314⟩,⟨Z1146,Z4956,Z1146,Z1146⟩,⟨(R Z2055 u39 39),Z5994,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 Z2979 126),(R (R Z7447 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z502,Z4313,Z502,Z502⟩,⟨Z1345,Z5109,Z1345,Z1345⟩,⟨Z2277,(R (R Z6314 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3384,(R Z7733 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z722 u110 110),Z4693,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1553,Z5334,Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z6829,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z178,Z4008,Z178,Z178⟩,⟨(R u24 Z1002 24),Z4832,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1832,(R Z5567 u106 106),Z1832,Z1832⟩,⟨(R u126 Z2778 126),Z7244,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z343,Z4152,Z343,Z343⟩,⟨(R Z1196 u88 88),Z4986,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,Z6066,Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z538 u27 27),Z4352,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1395 91),Z5152,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2333 45),Z6386,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R Z7781 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4751,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,(R Z5398 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2605 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1031,Z4890,Z1031,Z1031⟩,⟨Z1858,Z5638,Z1858,Z1858⟩,⟨(R u103 Z2832 103),(R Z7382 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z380,Z4202,Z380,Z380⟩,⟨(R u24 Z1213 24),Z5047,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2232,Z6146,Z2232,Z2232⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),Z7490,(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z560,Z4399,Z560,Z560⟩,⟨(R u60 Z1429 60),Z5204,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2446,Z6506,Z2446,Z2446⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z930,Z4774,Z930,Z930⟩,⟨(R Z1735 u38 38),Z5438,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z7054,Z2664,Z2664⟩⟩,⟨⟨Z281,Z4080,Z281,Z281⟩,⟨Z1091,Z4926,Z1091,Z1091⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5774,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R Z2887 u104 104),(R (R Z7417 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z465,Z4235,Z465,Z465⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5081 u106 106),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2249,Z6238,Z2249,Z2249⟩,⟨Z3323,Z7536,Z3323,Z3323⟩⟩,⟨⟨Z593,Z4516,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z6590,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4650 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5303,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z162,Z3982,Z162,Z162⟩,⟨Z989,Z4808,Z989,Z989⟩,⟨Z1820,Z5516,Z1820,Z1820⟩,⟨(R Z2757 u38 38),(R (R Z7191 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z328,Z4130,Z328,Z328⟩,⟨(R u24 Z1154 24),Z4962,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2122 109),Z6014,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4320,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1349,Z5117,Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6326 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3422,(R Z7740 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z750,Z4733,Z750,Z750⟩,⟨(R u29 Z1567 29),Z5342,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6839,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z183,(R Z4024 u106 106),Z183,Z183⟩,⟨(R u24 Z1006 24),(R Z4852 u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1836,Z5577,Z1836,Z1836⟩,⟨(R u63 Z2789 63),(R (R Z7296 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z347,(R Z4164 u106 106),Z347,Z347⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨Z2209,Z6086,Z2209,Z2209⟩,⟨(R u60 Z3068 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u91 Z544 91),Z4356,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1407 91),(R Z5174 u106 106),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6410,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3463,(R (R Z7802 u64 64) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z900,Z4755,Z900,Z900⟩,⟨(R (R Z1656 u80 80) u88 88),Z5408,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4060,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),Z4906,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1865 u104 104),Z5711,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2846,(R (R Z7402 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4212,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1217 24),Z5060,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2237,Z6170,Z2237,Z2237⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7513,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,Z4404,Z569,Z569⟩,⟨(R u91 Z1440 91),Z5212,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6534,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,Z4780,Z934,Z934⟩,⟨Z1754,Z5458,Z1754,Z1754⟩,⟨(R Z2675 u124 124),(R (R Z7073 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z285,(R Z4096 u106 106),Z285,Z285⟩,⟨(R u24 Z1108 24),Z4932,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2023 103),(R Z5839 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2895 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,Z4254,Z475,Z475⟩,⟨Z1309,Z5088,Z1309,Z1309⟩,⟨Z2253,(R Z6262 u104 104),Z2253,Z2253⟩,⟨Z3337,Z7547,Z3337,Z3337⟩⟩,⟨⟨Z600,Z4530,Z600,Z600⟩,⟨(R u93 Z1484 93),Z5242,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R Z6606 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z693 u16 16),(R Z4656 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z5317,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z166,Z3988,Z166,Z166⟩,⟨(R u24 Z994 24),Z4816,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1824,Z5536,Z1824,Z1824⟩,⟨(R u102 Z2770 102),(R (R Z7199 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z332,Z4135,Z332,Z332⟩,⟨Z1186,(R Z4972 u106 106),Z1186,Z1186⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R u63 Z3016 63),(R (R Z7459 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z513,Z4331,Z513,Z513⟩,⟨Z1356,Z5123,Z1356,Z1356⟩,⟨(R u45 Z2298 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3432,Z7748,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4737,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5366 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),(R Z6848 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z187,Z4030,Z187,Z187⟩,⟨Z1017,(R Z4861 u106 106),Z1017,Z1017⟩,⟨Z1840,Z5603,Z1840,Z1840⟩,⟨(R u63 Z2805 63),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z357,Z4170,Z357,Z357⟩,⟨(R u24 Z1205 24),Z5015,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2217,Z6106,Z2217,Z2217⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4377,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1411 91),Z5193,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6426,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3489,Z7833,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z907,Z4762,Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2633 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z255,Z4066,Z255,Z255⟩,⟨(R u29 Z1044 29),Z4911,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u104 104),(R Z5733 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u24 Z2853 24),(R (R Z7406 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4216,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1221 24),Z5067,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2241,Z6190,Z2241,Z2241⟩,⟨(R u126 Z3305 126),Z7524,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z579,Z4428,Z579,Z579⟩,⟨(R u91 Z1445 91),Z5218,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R Z2482 u104 104) u110 110),Z6554,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,Z4788,Z959,Z959⟩,⟨(R Z1787 u39 39),Z5467,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2679 u124 124),(R (R Z7078 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u102 Z289 102),Z4102,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1138,Z4941,Z1138,Z1138⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z5958,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z479,Z4270,Z479,Z479⟩,⟨Z1323,(R Z5095 u106 106),Z1323,Z1323⟩,⟨Z2257,Z6282,Z2257,Z2257⟩,⟨Z3352,Z7590,Z3352,Z3352⟩⟩,⟨⟨Z607,Z4535,Z607,Z607⟩,⟨(R u93 Z1489 93),Z5262,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6630,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z714,Z4675,Z714,Z714⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5323,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2552 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z174,Z3994,Z174,Z174⟩,⟨Z998,Z4822,Z998,Z998⟩,⟨Z1828,Z5545,Z1828,Z1828⟩,⟨(R u126 (R u102 Z2774 102) 126),Z7209,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4147,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1192,Z4980,Z1192,Z1192⟩,⟨Z2158,Z6046,Z2158,Z2158⟩,⟨(R u60 Z3054 60),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z525,Z4346,Z525,Z525⟩,⟨(R u91 Z1388 91),Z5143,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2321 109),Z6362,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3439,Z7756,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4744 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5375 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z6857 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z191,Z4034,Z191,Z191⟩,⟨Z1024,(R Z4883 u106 106),Z1024,Z1024⟩,⟨Z1848,Z5613,Z1848,Z1848⟩,⟨(R u103 Z2819 103),Z7311,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z365 24),Z4175,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1209 24),(R Z5037 u106 106),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2223,Z6130,Z2223,Z2223⟩,⟨(R u126 Z3202 126),(R (R Z7484 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u91 Z555 91),Z4382,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1425,Z5198,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6446 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z4769,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5432,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2648 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4071,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1077 93),Z4917,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z5743,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110)⟩,⟨Z2867,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z4230,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1278 u27 27),Z5074,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u60 Z2245 60),Z6206,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3318,(R Z7530 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z587 u16 16),Z4451,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1453,(R Z5228 u106 106),Z1453,Z1453⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R Z6570 u104 104),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z969,Z4794,Z969,Z969⟩,⟨(R u103 Z1797 103),(R Z5489 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2693 49),Z7084,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z294,Z4107,Z294,Z294⟩,⟨(R Z1142 u88 88),Z4948,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2049,Z5974,Z2049,Z2049⟩,⟨Z2946,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z491,Z4294,Z491,Z491⟩,⟨Z1333,Z5102,Z1333,Z1333⟩,⟨(R u60 Z2261 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3372,Z7688,Z3372,Z3372⟩⟩,⟨⟨(R Z614 u80 80),Z4540,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z5271,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),Z6690,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4571,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5294 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),Z6729,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z158,Z3974,Z158,Z158⟩,⟨(R u91 Z980 91),Z4803,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,Z5510,Z1815,Z1815⟩,⟨(R (R Z2731 u101 101) u125 125),Z7092,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨Z317,Z4126,Z317,Z317⟩,⟨(R Z1147 u88 88),(R Z4959 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z5998 u104 104),Z2083,Z2083⟩,⟨(R u126 Z2990 126),(R (R Z7450 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z506,Z4314,Z506,Z506⟩,⟨Z1346,Z5110,Z1346,Z1346⟩,⟨Z2286,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2286,Z2286⟩,⟨Z3385,Z7734,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z724,Z4694,Z724,Z724⟩,⟨(R u29 Z1555 29),Z5335,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6830,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z179,Z4012,Z179,Z179⟩,⟨Z1003,Z4833,Z1003,Z1003⟩,⟨Z1833,(R Z5568 u106 106),Z1833,Z1833⟩,⟨(R u102 Z2779 102),(R Z7265 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4161 u106 106),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1197 u88 88),Z4987,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,(R Z6070 u104 104),Z2197,Z2197⟩,⟨(R u60 Z3062 60),(R (R Z7468 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u91 Z541 91),Z4353,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1396 91),Z5153,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2336 45),Z6390,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R Z7797 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4752,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5399 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4052,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1035,Z4894,Z1035,Z1035⟩,⟨Z1859,Z5639,Z1859,Z1859⟩,⟨(R Z2835 u127 127),(R (R Z7398 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4203,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1214 24),Z5057,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2233,Z6154,Z2233,Z2233⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),Z7492,(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z565,Z4400,Z565,Z565⟩,⟨(R u60 Z1431 60),Z5208,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2456 u64 64),Z6510,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z931,(R Z4777 u106 106),Z931,Z931⟩,⟨Z1736,Z5439,Z1736,Z1736⟩,⟨Z2667,(R (R Z7068 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u102 Z282 102),Z4083,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1095,Z4927,Z1095,Z1095⟩,⟨(R u103 Z2020 103),Z5775,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7420 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z466,Z4236,Z466,Z466⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5082,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u60 Z2250 60),Z6242,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3328,Z7537,Z3328,Z3328⟩⟩,⟨⟨Z594,(R Z4525 u106 106),Z594,Z594⟩,⟨(R u29 Z1475 29),Z5237,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),Z6594,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4651 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5313,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z163,Z3983,Z163,Z163⟩,⟨(R u24 Z990 24),Z4809,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1821,Z5517,Z1821,Z1821⟩,⟨(R u126 Z2762 126),(R (R Z7192 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z329,Z4131,Z329,Z329⟩,⟨(R u24 Z1155 24),Z4966,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2128 109),Z6018,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7454 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4326,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1353,(R Z5120 u106 106),Z1353,Z1353⟩,⟨(R Z2293 u124 124),(R (R Z6330 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3424,(R Z7741 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4734,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5345 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2577 49),(R Z6840 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z184,Z4027,Z184,Z184⟩,⟨(R u24 Z1007 24),Z4853,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1837,Z5598,Z1837,Z1837⟩,⟨(R u63 Z2792 63),(R (R Z7298 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,⟨(R u24 Z1202 24),Z5007,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2210,Z6090,Z2210,Z2210⟩,⟨(R u60 Z3072 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z545,Z4369,Z545,Z545⟩,⟨(R u91 Z1408 91),Z5178,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2386 45),Z6414,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R Z7803 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z904,Z4757,Z904,Z904⟩,⟨(R (R Z1657 u80 80) u88 88),Z5418,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4062,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1039,Z4907,Z1039,Z1039⟩,⟨(R Z1866 u104 104),Z5712,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u24 Z2847 24),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4213,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1218 24),Z5062,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2238,(R (R Z6174 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7515,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4406,Z573,Z573⟩,⟨(R u91 Z1441 91),(R Z5215 u106 106),(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6538 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,Z4784,Z936,Z936⟩,⟨(R Z1762 u106 106),Z5459,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2676 u124 124),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u102 Z286 102),Z4099,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1111 24),Z4933,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z5843 u106 106),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u113 Z2921 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z476,Z4256,Z476,Z476⟩,⟨Z1310,Z5089,Z1310,Z1310⟩,⟨(R u60 Z2254 60),Z6266,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3339,Z7550,Z3339,Z3339⟩⟩,⟨⟨Z601,Z4531,Z601,Z601⟩,⟨(R u93 Z1485 93),Z5243,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z6614 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),(R Z4657 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5320 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2549 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z167,Z3990,Z167,Z167⟩,⟨(R u24 Z995 24),(R Z4819 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1825,Z5537,Z1825,Z1825⟩,⟨(R u126 Z2771 126),(R (R Z7200 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4136,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1187,Z4973,Z1187,Z1187⟩,⟨Z2152,Z6034,Z2152,Z2152⟩,⟨(R u91 Z3041 91),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z516,Z4332,Z516,Z516⟩,⟨Z1357,Z5138,Z1357,Z1357⟩,⟨(R u45 Z2302 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3433,Z7749,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z776,Z4738,Z776,Z776⟩,⟨(R u93 Z1582 93),Z5367,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z6849,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z188,Z4031,Z188,Z188⟩,⟨Z1018,Z4862,Z1018,Z1018⟩,⟨Z1843,Z5604,Z1843,Z1843⟩,⟨(R Z2810 u39 39),Z7307,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u24 Z359 24),Z4171,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1206 24),Z5016,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2219,(R (R Z6110 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4378,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1412 91),Z5194,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2409 109),Z6434,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,Z4763,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5425,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2645 60),(R (R Z6941 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z261,Z4067,Z261,Z261⟩,⟨Z1065,(R Z4914 u106 106),Z1065,Z1065⟩,⟨(R Z1870 u104 104),(R Z5734 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u24 Z2856 24),(R (R Z7407 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4226 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 Z1224 24),Z5068,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2242,Z6194,Z2242,Z2242⟩,⟨(R u126 Z3306 126),Z7525,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z580,Z4431,Z580,Z580⟩,⟨(R u91 Z1447 91),Z5222,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),Z6558,(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u27 27),Z4789,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1788 u39 39),Z5468,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2680 u124 124),(R (R Z7079 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4103,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1139,Z4942,Z1139,Z1139⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5962,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u113 Z2934 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,Z4272,Z483,Z483⟩,⟨Z1327,Z5096,Z1327,Z1327⟩,⟨(R u60 Z2258 60),(R Z6290 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3353,(R Z7605 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z611,Z4536,Z611,Z611⟩,⟨(R u93 Z1490 93),Z5263,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),Z6638,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4676,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1534 93),Z5329,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z175,Z3996,Z175,Z175⟩,⟨Z999,Z4827,Z999,Z999⟩,⟨Z1829,Z5546,Z1829,Z1829⟩,⟨(R u126 Z2775 126),Z7212,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z340,Z4148,Z340,Z340⟩,⟨Z1193,Z4981,Z1193,Z1193⟩,⟨Z2159,Z6050,Z2159,Z2159⟩,⟨(R u60 Z3055 60),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z530,Z4347,Z530,Z530⟩,⟨(R u91 Z1390 91),Z5144,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2324 109),Z6366,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,Z7757,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5376,Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z192,Z4035,Z192,Z192⟩,⟨Z1025,(R Z4884 u106 106),Z1025,Z1025⟩,⟨Z1852,(R Z5632 u106 106),Z1852,Z1852⟩,⟨Z2820,Z7313,Z2820,Z2820⟩⟩,⟨⟨Z366,Z4190,Z366,Z366⟩,⟨(R u24 Z1210 24),(R Z5038 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2224,Z6134,Z2224,Z2224⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z556,(R Z4394 u106 106),Z556,Z556⟩,⟨(R u60 Z1426 60),(R Z5201 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2421 109),Z6494,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z923,Z4770,Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5433,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,(R Z6951 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z275,Z4072,Z275,Z275⟩,⟨(R u93 Z1082 93),Z4922,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R Z5768 u106 106),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110)⟩,⟨Z2868,(R (R Z7412 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z447 65),Z4231,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5075,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2246,Z6210,Z2246,Z2246⟩,⟨Z3319,Z7532,Z3319,Z3319⟩⟩,⟨⟨(R Z588 u16 16),Z4452,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1456,Z5229,Z1456,Z1456⟩,⟨(R u49 Z2490 49),Z6574,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u91 Z970 91),Z4795,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u103 Z1798 103),(R Z5490 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2694 49),Z7085,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,⟨(R Z1143 u88 88),Z4952,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2050,Z5978,Z2050,Z2050⟩,⟨(R u60 Z2950 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z496,Z4295,Z496,Z496⟩,⟨Z1342,Z5104,Z1342,Z1342⟩,⟨(R u60 Z2262 60),(R (R Z6309 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3373,Z7691,Z3373,Z3373⟩⟩,⟨⟨Z615,(R Z4563 u106 106),Z615,Z615⟩,⟨(R u93 Z1496 93),Z5272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z6694,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4572,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),Z5298,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z159,Z3976,Z159,Z159⟩,⟨(R u91 Z982 91),(R Z4806 u106 106),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1818,(R Z5514 u106 106),Z1818,Z1818⟩,⟨Z2734,(R Z7157 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z322 u39 39),Z4127,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1148,Z4960,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z6002,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7451 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z507 u106 106),Z4316,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1347,Z5111,Z1347,Z1347⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6321 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3388,Z7735,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),Z4695,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5336,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),Z6832,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z181,(R Z4022 u106 106),Z181,Z181⟩,⟨Z1004,Z4834,Z1004,Z1004⟩,⟨Z1834,Z5572,Z1834,Z1834⟩,⟨(R u126 (R u102 Z2780 102) 126),Z7276,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4162 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1198 u88 88),Z5002,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨(R u60 Z3066 60),(R (R Z7469 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z542,Z4354,Z542,Z542⟩,⟨(R u91 Z1400 91),(R Z5172 u106 106),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2382,Z6394,Z2382,Z2382⟩,⟨Z3460,(R Z7798 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,Z4753,Z883,Z883⟩,⟨(R Z1654 u88 88),Z5403,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),Z6910,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4055,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),Z4904,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,Z5643,Z1860,Z1860⟩,⟨Z2840,(R (R Z7400 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4210,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1215 24),Z5058,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2235,Z6162,Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7494,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨(R u60 Z1432 60),Z5209,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2457 u16 16),Z6518,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z932,Z4778,Z932,Z932⟩,⟨(R u102 Z1750 102),Z5454,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2670,(R (R Z7069 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u102 Z283 102),Z4084,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1098 24),(R Z4930 u106 106),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u103 Z2021 103),Z5779,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7421 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z471,Z4239,Z471,Z471⟩,⟨(R u93 Z1299 93),Z5083,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2251,Z6254,Z2251,Z2251⟩,⟨Z3333,(R Z7538 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z595,(R Z4527 u106 106),Z595,Z595⟩,⟨(R u29 Z1477 29),(R Z5240 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z6598 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5314,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z164,Z3984,Z164,Z164⟩,⟨Z992,Z4813,Z992,Z992⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨Z2764,(R (R Z7195 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z330 103),Z4132,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1158 24),Z4968,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2133 u106 106),Z6022,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7455 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z511 u106 106),Z4328,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1354,Z5121,Z1354,Z1354⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6334 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3427,(R Z7742 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4735,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5347,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2578 49),Z6841,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z185,Z4028,Z185,Z185⟩,⟨(R u24 Z1008 24),Z4854,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1838,(R Z5601 u106 106),Z1838,Z1838⟩,⟨(R u63 Z2796 63),(R (R Z7304 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z354,Z4167,Z354,Z354⟩,⟨(R u24 Z1203 24),Z5008,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2211,Z6094,Z2211,Z2211⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u91 Z546 91),Z4370,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1409 91),Z5179,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6418 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3467,(R Z7804 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z905,Z4758,Z905,Z905⟩,⟨(R (R Z1658 u80 80) u88 88),Z5420,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z4063,Z247,Z247⟩,⟨(R Z1040 u88 88),Z4908,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1867 u104 104),Z5713,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u24 Z2850 24),(R (R Z7404 u16 16) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4214,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1219 24),Z5063,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2239,Z6178,Z2239,Z2239⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7516,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z574,Z4425,Z574,Z574⟩,⟨(R u91 Z1442 91),Z5216,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6542,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z957 u27 27),Z4785,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨Z2677,(R (R Z7075 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z287,Z4100,Z287,Z287⟩,⟨Z1114,Z4937,Z1114,Z1114⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z5853,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z477,Z4258,Z477,Z477⟩,⟨Z1321,Z5091,Z1321,Z1321⟩,⟨Z2255,Z6270,Z2255,Z2255⟩,⟨Z3341,(R Z7551 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z605,Z4532,Z605,Z605⟩,⟨(R u93 Z1486 93),Z5258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R Z6618 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),(R Z4659 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5321,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z172,Z3991,Z172,Z172⟩,⟨(R u24 Z996 24),Z4820,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1826,Z5538,Z1826,Z1826⟩,⟨(R u102 Z2772 102),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z334,Z4138,Z334,Z334⟩,⟨Z1190,Z4974,Z1190,Z1190⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨(R u91 Z3045 91),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z517,(R Z4342 u106 106),Z517,Z517⟩,⟨Z1358,(R Z5141 u106 106),Z1358,Z1358⟩,⟨(R (R u45 Z2312 45) u61 61),Z6350,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3434,Z7750,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4740,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5368,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2589 49),(R Z6855 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z189,Z4032,Z189,Z189⟩,⟨Z1019,Z4863,Z1019,Z1019⟩,⟨Z1846,(R Z5610 u106 106),Z1846,Z1846⟩,⟨(R u103 Z2816 103),Z7309,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z360,Z4172,Z360,Z360⟩,⟨(R u24 Z1207 24),Z5017,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2220,Z6114,Z2220,Z2220⟩,⟨(R u126 Z3195 126),(R (R Z7481 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z551,Z4379,Z551,Z551⟩,⟨Z1413,Z5195,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6438,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,Z4764,Z920,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5426,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2646 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z264,Z4068,Z264,Z264⟩,⟨(R u93 Z1070 93),Z4915,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5738,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u24 Z2859 24),(R (R Z7408 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4227 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5069,Z1254,Z1254⟩,⟨Z2243,Z6198,Z2243,Z2243⟩,⟨(R (R Z3315 u124 124) u127 127),Z7526,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z581,Z4447,Z581,Z581⟩,⟨Z1450,Z5224,Z1450,Z1450⟩,⟨(R (R Z2484 u80 80) u110 110),Z6562,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z962 u27 27),(R Z4792 u106 106),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1789,Z5469,Z1789,Z1789⟩,⟨(R u49 Z2682 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4104,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1140,Z4946,Z1140,Z1140⟩,⟨Z2047,Z5966,Z2047,Z2047⟩,⟨(R u113 Z2939 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z486,(R Z4286 u106 106),Z486,Z486⟩,⟨Z1329,Z5097,Z1329,Z1329⟩,⟨(R u60 Z2259 60),(R (R Z6294 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3357,Z7612,Z3357,Z3357⟩⟩,⟨⟨(R Z612 u80 80),Z4538,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),Z5264,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4679,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5330,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2554 113),Z6799,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z176,Z4006,Z176,Z176⟩,⟨(R u24 Z1000 24),Z4828,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1830,Z5547,Z1830,Z1830⟩,⟨(R u102 Z2776 102),Z7221,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z341 103),Z4150,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1194,(R Z4984 u106 106),Z1194,Z1194⟩,⟨Z2160,Z6058,Z2160,Z2160⟩,⟨(R u60 Z3056 60),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z533 u27 27),Z4348,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u91 Z1391 91),(R Z5150 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6374,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨Z3452,(R Z7769 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4746,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5377,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6863,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z193,Z4036,Z193,Z193⟩,⟨Z1029,(R Z4885 u106 106),Z1029,Z1029⟩,⟨Z1853,(R Z5633 u106 106),Z1853,Z1853⟩,⟨(R u103 Z2823 103),Z7314,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u24 Z369 24),Z4194,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1211 24),Z5042,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2229,(R Z6138 u104 104),Z2229,Z2229⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7486 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4395 u106 106),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1427,Z5202,Z1427,Z1427⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6498,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,Z4771,Z926,Z926⟩,⟨Z1712,(R Z5436 u106 106),Z1712,Z1712⟩,⟨Z2660,(R Z7021 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z276,Z4078,Z276,Z276⟩,⟨(R u93 Z1083 93),Z4923,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5769 u106 106),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2871,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z455,Z4232,Z455,Z455⟩,⟨(R u93 Z1286 93),Z5077,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z6218,Z2247,Z2247⟩,⟨Z3320,Z7533,Z3320,Z3320⟩⟩,⟨⟨(R Z590 u16 16),Z4454,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1465 u124 124),Z5230,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2491 49),Z6578,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3595⟩⟩,⟨⟨⟨Z146,Z3884,Z146,Z146⟩,⟨(R u91 Z971 91),Z4799,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R u113 Z2708 113),Z7086,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z302,Z4122,Z302,Z302⟩,⟨(R Z1144 u88 88),Z4953,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5986,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u60 Z2961 60),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z497,Z4296,Z497,Z497⟩,⟨Z1343,Z5105,Z1343,Z1343⟩,⟨Z2273,(R (R Z6310 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3375,Z7699,Z3375,Z3375⟩⟩,⟨⟨(R Z616 u80 80),(R Z4564 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5273,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2519 113),(R Z6698 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38673 ok38673)
