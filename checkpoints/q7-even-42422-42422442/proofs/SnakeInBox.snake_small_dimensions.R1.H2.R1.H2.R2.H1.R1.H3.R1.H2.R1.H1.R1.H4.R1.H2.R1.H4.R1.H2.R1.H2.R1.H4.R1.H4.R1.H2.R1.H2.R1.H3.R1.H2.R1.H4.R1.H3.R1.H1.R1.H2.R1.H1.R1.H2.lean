import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 8781695088973470040072) (lf 57349)) (node (lf 466953) (lf 1135014320561684532) (lf 9076870070726705397868) (lf 466953)) (node (lf 57729796874309) (lf 1144030862041055262) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 738675560569667598) (lf 7986864231) (lf 7986864231))) (node (node (lf 7305658333200028598407) (lf 3473761) (lf 972859992816402452) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 963882476215304259) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 7896071250339426730030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 140754334023716) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 105562780491840) (lf 1153049058962374692) (lf 14026940559)) (node (lf 466997) (lf 819750799357165614) (lf 466997) (lf 466997)) (node (lf 8117540287063797563540) (lf 1008906378532208694) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805995245751) (lf 138003206422598) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 864785690750451747) (lf 972886384317087812) (lf 1269899)) (node (lf 1144019871287656622) (lf 810742494416699422) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114587351) (lf 108862054031430) (lf 17114587351) (lf 17114587351)) (node (lf 3318163) (lf 7305541231908302716936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3227973) (lf 972867688861040652) (lf 1335435)) (node (lf 3020251173) (lf 1008906378532118582) (lf 3020251173) (lf 3020251173)) (node (lf 119310502125705) (lf 7527082324569524437036) (lf 119310502125705) (lf 119310502125705)) (node (lf 860233) (lf 1130537656418992142) (lf 860233) (lf 860233))) (node (node (lf 9597722763) (lf 3342703) (lf 140751985082388) (lf 9597722763)) (node (lf 101716973625493) (lf 963886881576763476) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 8265096203806836424750) (lf 1712209) (lf 1712209)) (node (lf 140753462198504) (lf 1071947981182058534) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 3556941829) (lf 117660831580246) (lf 972886382303821862) (lf 3556941829)) (node (lf 1548459) (lf 963869285968166964) (lf 1548459) (lf 1548459)) (node (lf 118211661586583) (lf 918839882334961728) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716105818168) (lf 1130531063778312272) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 303139) (lf 1135001675037114412) (lf 8707908145663846449220) (lf 303139)) (node (lf 1663171) (lf 95662746484766) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 1130511267736879112) (lf 15101272273) (lf 15101272273)) (node (lf 3162383) (lf 6789140484234552836104) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 972885281047347212) (lf 9463472261)) (node (lf 1062952877763674252) (lf 954868685058244672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 9298023798844391161900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792478797) (lf 1071941933398343700) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 3539325) (lf 1108004265656238102) (lf 112711552835723)) (node (lf 65424633258007) (lf 1135030259721961539) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206673) (lf 7822284277342989189172) (lf 15101206673) (lf 15101206673)) (node (lf 8389566579) (lf 1130531062167699512) (lf 8389566579) (lf 8389566579))) (node (node (lf 47832447049751) (lf 98966985670686) (lf 7674728341350577111096) (lf 47832447049751)) (node (lf 532541) (lf 954868683783176256) (lf 532541) (lf 532541)) (node (lf 14564384969) (lf 9371909865326282195008) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 138005085618292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1026919682631049378) (lf 95668451000366) (lf 1153049061244076102) (lf 1026919682631049378)) (node (lf 125908377247941) (lf 864791188308672542) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 1107970729612066824) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 7231952413996934955016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 6789149494732342476814) (lf 1543626759)) (node (lf 1071961176664260750) (lf 1144019866924638272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 8265105209906579554348) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484269) (lf 828752499644497956) (lf 16980484269) (lf 16980484269))) (node (node (lf 43433863667727) (lf 13087408158) (lf 9076626836764408348708) (lf 43433863667727)) (node (lf 135801968320663) (lf 123154966773790) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158293) (lf 9298167918430513791028) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513849524) (lf 1044942876092203076) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1777815) (lf 117660831105054) (lf 1153035866164822072) (lf 1777815)) (node (lf 4362592311) (lf 1144026465202847820) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 9298167931624653324364) (lf 1826971) (lf 1826971)) (node (lf 141304359002337) (lf 1099008061853302892) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 319525) (lf 864790088998453300) (lf 1153055658985029712) (lf 319525)) (node (lf 98531217821735768159698950) (lf 918844280247222302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564517) (lf 1130511268005314572) (lf 7852564517) (lf 7852564517)) (node (lf 3244331) (lf 972886380290555912) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 9003074032256896827400) (lf 286739)) (node (lf 1400875) (lf 864791188308672547) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023300) (lf 1144037459110920222) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 1130504671069667342) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 3162467) (lf 9002839851673342902292) (lf 110510650499207)) (node (lf 31339638579221) (lf 1008918473160097859) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523139655) (lf 7527172397661583638574) (lf 44535523139655) (lf 44535523139655)) (node (lf 1144045712696983726) (lf 1130511269750145062) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14026940553) (lf 112159850332195) (lf 1153055656032239652) (lf 14026940553)) (node (lf 12953526455) (lf 95667175931950) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834291348) (lf 8265105215404137693238) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135805189939383) (lf 1130533262130511942) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 19059408908) (lf 918828887084204067) (lf 972891881875308612) (lf 19059408908)) (node (lf 17248559295) (lf 918828887084204062) (lf 17248559295) (lf 17248559295)) (node (lf 23623114832) (lf 698136016694919176) (lf 23623114832) (lf 23623114832)) (node (lf 3449251) (lf 6051171642093026263048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 9002749775282748817420) (lf 7158066364012550996100)) (node (lf 3020201997) (lf 1135014320695902262) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 9297969755648862617644) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 747682760227078164) (lf 1925227) (lf 1925227))) (node (node (lf 13624270987) (lf 3408249) (lf 9076536757075279380502) (lf 13624270987)) (node (lf 134702322458773) (lf 1135023662652096579) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 9298167915131978907694) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753327947984) (lf 1130538757541249062) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 12147925139) (lf 138548129792035) (lf 1153035864956862502) (lf 12147925139)) (node (lf 1564843) (lf 864791193677463606) (lf 1564843) (lf 1564843)) (node (lf 135804116066455) (lf 9298077853035035983936) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 1071971068778758224) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 1144008874291871788) (lf 1153055658179723332) (lf 1351843)) (node (lf 42336097181701) (lf 1135002771930857502) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 1130517864806744072) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 8707601867903835865096) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 1153035863212032012) (lf 10000375941)) (node (lf 3154468903) (lf 963875884313002048) (lf 3154468903) (lf 3154468903)) (node (lf 7181295691) (lf 918828887218683948) (lf 7181295691) (lf 7181295691)) (node (lf 68726792233005) (lf 1130504671606538262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 3441023) (lf 972868789983297572) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 1144052854756982908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7718215763) (lf 9371810779537410097204) (lf 7718215763) (lf 7718215763)) (node (lf 7852433461) (lf 1130534360702631992) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429642899) (lf 100060054863902) (lf 1153029269094957112) (lf 14429642899)) (node (lf 8389107765) (lf 1144019868133081152) (lf 8389107765) (lf 8389107765)) (node (lf 15101272265) (lf 918844280381472840) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 17181925592) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1008901980485435427) (lf 1153056757825585222) (lf 1368103)) (node (lf 7822338331541218279556) (lf 954863182198259742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 140754333794312) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 8560117987306438590472) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 1153022669206519822) (lf 4764917767)) (node (lf 4362461229) (lf 109956397858851) (lf 4362461229) (lf 4362461229)) (node (lf 12249124497688531386380) (lf 8264952088618760306734) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 130307497500845) (lf 1130512369127571492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387275) (lf 107213927612460) (lf 8560181053094384680996) (lf 96216999387275)) (node (lf 9076626847213796245654) (lf 810742500590780460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308434414017740820) (lf 7527136373262611120182) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 1071964473856475204) (lf 2023543) (lf 2023543))) (node (node (lf 1220745) (lf 138546787147806) (lf 1098997068683182136) (lf 1220745)) (node (lf 4228309039) (lf 138548129792078) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 1135024762163740750) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 140753327317100) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 466983) (lf 107214463942708) (lf 1099005866923688040) (lf 466983)) (node (lf 1035945575462789314) (lf 1135017065582231582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 118757658820620) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 972891877848776712) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1153056753664835592) (lf 1204357)) (node (lf 11745468587) (lf 900827140072210486) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 7084333445201925619756) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1130512367651176462) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004101) (lf 3178861) (lf 7674737328758622568468) (lf 13490004101)) (node (lf 64324987297813) (lf 116561319460942) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028197556295) (lf 9371846805035894243374) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248936169) (lf 1130517866820010022) (lf 17248936169) (lf 17248936169))) (node (node (lf 5570207763) (lf 10939924558) (lf 8560118003799113007142) (lf 5570207763)) (node (lf 499763) (lf 1135002773273673774) (lf 499763) (lf 499763)) (node (lf 1540295949585891398) (lf 9372080996614564446262) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1112522164304265398) (lf 1130538759688732742) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 157234323775510) (lf 107213927071788) (lf 9076734940747651481668) (lf 157234323775510)) (node (lf 1153027620231151800) (lf 1008900880973791262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321433) (lf 1130485978969063432) (lf 15101321433) (lf 15101321433)) (node (lf 3383707) (lf 7231790284410349322248) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 7231952416195958210572) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 900825483422752832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668971721) (lf 8264961094718503436332) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960523) (lf 936833944576983060) (lf 7449960523) (lf 7449960523))) (node (node (lf 3020005387) (lf 3187075) (lf 972885281718435862) (lf 3020005387)) (node (lf 9002839869819446395028) (lf 1008923970718318659) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 7379517383576880857140) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986896947) (lf 1130511270958104632) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295670933) (lf 139647641436227) (lf 140751985229862) (lf 14295670933)) (node (lf 1466523) (lf 954863186225037366) (lf 1466523) (lf 1466523)) (node (lf 9076770979996205891734) (lf 1008911876090347584) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056435) (lf 1130538760359821392) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 819750800632234030) (lf 9002947965552190685254) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 900818886352863262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1044920334828765192) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 7231871349203642138632) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 140751985016844) (lf 13221666949)) (node (lf 7449468943) (lf 1008911876090257472) (lf 7449468943) (lf 7449468943)) (node (lf 15772246155) (lf 9298077842039919706156) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 138003206029334) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828891648401546) (lf 107214061027363) (lf 1153012775078117412) (lf 918828891648401546)) (node (lf 105015777091751) (lf 98965710602270) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150867) (lf 7822338320538517733428) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 140754334187576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 105557613084702) (lf 9002902921859335503928) (lf 118209782145171)) (node (lf 12953559221) (lf 1008916277358231624) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 963880277192065096) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529086) (lf 1130534363923857512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005875364007) (lf 1135002774548742190) (lf 1098997070293794896) (lf 127005875364007)) (node (lf 1630279) (lf 900825483422728222) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 7305793433487435923464) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 972891878251429902) (lf 11208302727)) (node (lf 1466419) (lf 1008916280780783688) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 7896026214343152943150) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 1044925281758674980) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95667176464522) (lf 98966986424372) (lf 1044953871812460580) (lf 95667176464522)) (node (lf 35737953558581) (lf 918828891647868972) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 8265006136212335362102) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800663) (lf 1130538759554515012) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563844233) (lf 139651063988254) (lf 9003056044246666379320) (lf 14563844233)) (node (lf 8523341871) (lf 1144030863249358932) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 8265105231896812109908) (lf 15101305037) (lf 15101305037)) (node (lf 1157564759124213952) (lf 1130538762373087342) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 7046897703) (lf 963869287243235380) (lf 1108015265201700972) (lf 7046897703)) (node (lf 1035945575395639430) (lf 1008918473160097822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 1130533258238197772) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 9076734907762302648328) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 972858892767887372) (lf 1204359)) (node (lf 15772016811) (lf 963870386754863158) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013063) (lf 8264925065921484406828) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781959) (lf 1130531059349127182) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3342701) (lf 1044953870738718740) (lf 1006739467)) (node (lf 93091568025198314593222676) (lf 138551552344142) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12322920481182758551622) (lf 954858784151945262) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906709713) (lf 1044926383417786406) (lf 15906709713) (lf 15906709713))) (node (node (lf 7748434236364146507923) (lf 116557896908867) (lf 1153022670817132582) (lf 7748434236364146507923)) (node (lf 417835) (lf 900818891184865332) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 7896107289032050409536) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986815033) (lf 118761215713360) (lf 7986815033) (lf 7986815033))) (node (node (lf 1843345) (lf 1008900885470511148) (lf 1071975471724216388) (lf 1843345)) (node (lf 614467) (lf 819750793317302302) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 1130494775062216712) (lf 15101305049) (lf 15101305049)) (node (lf 3178765) (lf 7305586267904576503816) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 8707691942095406694412) (lf 4630618117)) (node (lf 130304812884109) (lf 918839882200670272) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560262142083443769540) (lf 864785691690139692) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 1044920335634071572) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167751181) (lf 3416479) (lf 1044953870872936470) (lf 5167751181)) (node (lf 31339772796951) (lf 1135024766928781398) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027432081) (lf 9371765743541136310324) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 1130517868027969592) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 95660598911006) (lf 9076861025044543668262) (lf 30238650327059)) (node (lf 2056347) (lf 1144014370574942262) (lf 2056347) (lf 2056347)) (node (lf 119311441764553) (lf 9298113881832055013440) (lf 119311441764553) (lf 119311441764553)) (node (lf 1711436586065690684) (lf 127557845606504) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 125906229502117) (lf 878307492130979886) (lf 1062968272603676742) (lf 125906229502117)) (node (lf 125907840344261) (lf 963869282075574302) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 1071941932593037320) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 8560036922513145774088) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 972858892902105102) (lf 1006706695)) (node (lf 131403384938639) (lf 1135012667535679552) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 1008900880974069804) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 1130534358420930582) (lf 16980484325) (lf 16980484325))) (node (node (lf 25840603750411) (lf 116561319460899) (lf 972878685588095012) (lf 25840603750411)) (node (lf 100617327796375) (lf 112159850332190) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 1008905279020580916) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 1130517868833275972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659209) (lf 13086867486) (lf 8560226100085774745656) (lf 10134659209)) (node (lf 16980091061) (lf 954875280852942924) (lf 16980091061) (lf 16980091061)) (node (lf 1810587) (lf 9372081006510169096264) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 1130538761970434152) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1035927981531652258) (lf 819754099167117364) (lf 1153049061915164752) (lf 1035927981531652258)) (node (lf 98531217821735768226848834) (lf 963875879145439262) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 1130494775330652172) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 8707745983091911983112) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 140751985033230) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 1144024269602144328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 7379562416274619760686) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 1130537657895387172) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9731956877) (lf 100066498052150) (lf 1108004266595762212) (lf 9731956877)) (node (lf 4362543159) (lf 1008900884195442732) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 8265042165009354391606) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162455) (lf 936857584546742342) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1777849) (lf 810742501865848876) (lf 1153052358839484472) (lf 1777849)) (node (lf 17114341567) (lf 1135030261064368224) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 9298167937122211463254) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 140754334695542) (lf 3219847) (lf 3219847))) (node (node (lf 860197) (lf 1008905279020490804) (lf 140753998905462) (lf 860197)) (node (lf 40136939708425) (lf 138546787237918) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 1130537656284774412) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 1098997065461956616) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 9003056017858387312648) (lf 90117)) (node (lf 860217) (lf 1144013272338382900) (lf 1153056760375722092) (lf 860217)) (node (lf 44535120437257) (lf 1008923970718318622) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 747682759824424974) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122313) (lf 3490145) (lf 972867689397911572) (lf 1122313)) (node (lf 16308953267) (lf 963882483530252364) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 8265006131814288850990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 828753601303609382) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 107215269789760) (lf 8781713118765142343716) (lf 9731940489)) (node (lf 532537) (lf 864786795630952494) (lf 532537) (lf 532537)) (node (lf 9003002018649834406036) (lf 1135007169977630774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310323415) (lf 1044943975603830854) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 4093812749) (lf 864785697394393132) (lf 8560181070686570725444) (lf 4093812749)) (node (lf 1581121) (lf 819749693805658142) (lf 1581121) (lf 1581121)) (node (lf 139653010940118) (lf 130852286586990) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326211) (lf 972854494452875272) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3293509) (lf 8560027917512914272268) (lf 1597579)) (node (lf 3020251149) (lf 1008913531129298998) (lf 3020251149) (lf 3020251149)) (node (lf 128106595147913) (lf 810742496161595436) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 1130538755930636302) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 3482023) (lf 9076861015148939018260) (lf 11476770955)) (node (lf 134702591025317) (lf 1008922871206674499) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523156041) (lf 9298113871936450363438) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723298000) (lf 1130534359494672422) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5704425477) (lf 123154966773795) (lf 1153030367398641702) (lf 5704425477)) (node (lf 1548443) (lf 1008905282241953844) (lf 1548443) (lf 1548443)) (node (lf 135804116164759) (lf 7822338327135587500096) (lf 135804116164759) (lf 135804116164759)) (node (lf 206716105719864) (lf 1062963871671484496) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 319523) (lf 1135001672419401772) (lf 9076843027138708570180) (lf 319523)) (node (lf 1728707) (lf 954858784151683102) (lf 1728707) (lf 1728707)) (node (lf 17248821465) (lf 891797947497889800) (lf 17248821465) (lf 17248821465)) (node (lf 3211535) (lf 7674584199774221926408) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 1153029266142167052) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 954868679756505152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 9371810775139363586092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 59930564993069) (lf 1130537656821645332) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 95117487743109) (lf 3359103) (lf 140751985098774) (lf 95117487743109)) (node (lf 65424633159703) (lf 1135030264486920288) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 7896071253637961613364) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566565) (lf 1062950677531951160) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256632915856606773254) (lf 98960543219742) (lf 972885284000137272) (lf 10256632915856606773254)) (node (lf 8389140541) (lf 963875883037933632) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 9298167925027583557696) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345000124) (lf 138005219836022) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026915284114751620) (lf 107214061289518) (lf 9076861042636729712710) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 900819985864507422) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1130538755527983112) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 7305739390291907379208) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 972868788506902542) (lf 2617368583)) (node (lf 1071961176664227982) (lf 1144021520621748288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 9298167914032467279916) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 1130504672546062372) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448981879698046982) (lf 94567664025635) (lf 1153022670682914852) (lf 9961448981879698046982)) (node (lf 7010591510958326464662) (lf 138548129792030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 9371954894725486215220) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 1130531062973005892) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416376969) (lf 123151745310750) (lf 1044953873154637880) (lf 12416376969)) (node (lf 4362592303) (lf 116557896908878) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 9371954907919625748556) (lf 1728715) (lf 1728715)) (node (lf 141304359002305) (lf 1130537662727225452) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3825524773) (lf 878307492533633076) (lf 1153056758496673872) (lf 3825524773)) (node (lf 127008023060679) (lf 109956397858846) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 891797947766325260) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 8560181037701221892104) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 9076861008551869251592) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 864791194952532022) (lf 3154485291) (lf 3154485291)) (node (lf 12101424440460528091144) (lf 1144052852273938462) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 882790748645785614) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 3195235) (lf 7305793440084505690132) (lf 13490004103)) (node (lf 31339638464533) (lf 1008918479804039244) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 900815588220796974) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960233) (lf 891803996086911014) (lf 16040960233) (lf 16040960233))) (node (node (lf 936828446616682632) (lf 112159850332227) (lf 7231952430489609371686) (lf 936828446616682632)) (node (lf 12953526453) (lf 954858788178526254) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 9298122883533751631926) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365782) (lf 1130534361642156102) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 156134677839884) (lf 918828892922937388) (lf 8560226106682844512324) (lf 156134677839884)) (node (lf 12953559225) (lf 94563234840606) (lf 12953559225) (lf 12953559225)) (node (lf 2883681) (lf 1130481580922486792) (lf 2883681) (lf 2883681)) (node (lf 3482023) (lf 6124958618387998687240) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1153011673955860492) (lf 1089541)) (node (lf 7315234853) (lf 1144014371850010678) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906181) (lf 9371756731943835041836) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 1130494775867523092) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3424633) (lf 7305658333195195957270) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 1135023667417153620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632502292552) (lf 9371954891426951331886) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 140748629696550) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 138549405024380) (lf 1044953871946678310) (lf 14295408787)) (node (lf 1564827) (lf 900819990696493110) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571270) (lf 9371864829330008408128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007731) (lf 1130534362313244752) (lf 1007731) (lf 1007731))) (node (node (lf 1368227) (lf 1144021519279570988) (lf 972891882009526342) (lf 1368227)) (node (lf 55531042086981) (lf 1144009971319816222) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 118757658787848) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 9002749773083725561864) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3211601) (lf 1044953870201847820) (lf 11074117765)) (node (lf 7449468971) (lf 963875879145463872) (lf 7449468971) (lf 7449468971)) (node (lf 99740291179273090748661770) (lf 7822338316140471222316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429720636300764741676) (lf 891797948437413910) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 774698310208405636) (lf 3473791) (lf 8560036937906308562980) (lf 774698310208405636)) (node (lf 93696104703966975552176150) (lf 1144052856904466556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5704933395) (lf 7527172400960118521908) (lf 5704933395) (lf 5704933395)) (node (lf 68727329300565) (lf 1130537659237564472) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282159239) (lf 107214597963806) (lf 7674737348549831868472) (lf 12282159239)) (node (lf 499757) (lf 918844284810657864) (lf 499757) (lf 499757)) (node (lf 1008925627905638600) (lf 7822338331533634011208) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1720444884832141422) (lf 1062977065811017832) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3691372583) (lf 1008901980485607470) (lf 1044953874765250640) (lf 3691372583)) (node (lf 8412634141899923931268) (lf 1008906378532012062) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 698136016963354636) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 8707691939896383438856) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 972885281181564942) (lf 4765048839)) (node (lf 532527) (lf 109964249645128) (lf 532527) (lf 532527)) (node (lf 12249124496039062568972) (lf 7084369475098456277038) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127393965) (lf 118758262923300) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96216999387271) (lf 95668451541038) (lf 8707755005684329529380) (lf 96216999387271)) (node (lf 9076653869361651826838) (lf 819749699845537836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531287650685190164) (lf 864791189248278582) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8523800691) (lf 1130534361507938372) (lf 8523800691) (lf 8523800691))) (node (node (lf 1515669) (lf 138551552344094) (lf 1108004267937939512) (lf 1515669)) (node (lf 4228309023) (lf 139647641436238) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1135030259721961550) (lf 1663131) (lf 1663131)) (node (lf 17249050849) (lf 140754334613612) (lf 17249050849) (lf 17249050849))) (node (node (lf 319497) (lf 954862087988478004) (lf 1108013066178445416) (lf 319497)) (node (lf 963880284776317062) (lf 1144024264971190302) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 1044920335097200652) (lf 15638241445) (lf 15638241445)) (node (lf 3326257) (lf 8560226073697495678984) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 7231790286609372577804) (lf 1335429)) (node (lf 11611234443) (lf 107214598160438) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125765) (lf 7527055302971760164908) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 936833944174329870) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490069641) (lf 3195245) (lf 972886381095862292) (lf 13490069641)) (node (lf 93089501971846011145191444) (lf 117660831105102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 43435743043599) (lf 918829986730311726) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040927441) (lf 118758397141030) (lf 16040927441) (lf 16040927441))) (node (node (lf 3422740499) (lf 9664315459) (lf 8707691956389057855526) (lf 3422740499)) (node (lf 1007677) (lf 1144009972528431150) (lf 1007677) (lf 1007677)) (node (lf 1540278906820018198) (lf 7527172407557188288576) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1144050110474928310) (lf 140750777180230) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 157234323775502) (lf 963864884029186092) (lf 1153035866970128452) (lf 157234323775502)) (node (lf 1597507) (lf 1135001672419213342) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 738675560167014408) (lf 15101321425) (lf 15101321425)) (node (lf 3178761) (lf 7305577260705321746440) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 7305739392490930634764) (lf 4630585349)) (node (lf 130303739125925) (lf 900827140743299136) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 9371765739143089799212) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960491) (lf 1130517865612050452) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167489035) (lf 3219847) (lf 972886381230080022) (lf 5167489035)) (node (lf 9002857884217955877012) (lf 1008923977362178134) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 819754093462863924) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395719213236274) (lf 891813891691561016) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 117110136283269) (lf 94560953065502) (lf 8707908129171172032550) (lf 117110136283269)) (node (lf 2056371) (lf 963870385479794742) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061472918) (lf 1135012667535769664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 140751448268880) (lf 2056427) (lf 2056427))) (node (node (lf 3557138469) (lf 878301994572759086) (lf 9076734941847163109446) (lf 3557138469)) (node (lf 97926681115941660810297348) (lf 918833285130780702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 1130531058946473992) (lf 843811) (lf 843811)) (node (lf 3162391) (lf 7305658325498614562824) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3195219) (lf 1153049057351761932) (lf 13221798021)) (node (lf 61026049777679) (lf 1008913531800387648) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 9371864818334892130348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 1044920335768289302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891447050372) (lf 98966985793588) (lf 7231952429390097743908) (lf 918828891447050372)) (node (lf 101717107859607) (lf 100065222246430) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 8265060178308352278580) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 891820488761327684) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145159) (lf 107215269134366) (lf 9076689898154307928120) (lf 118209782145159)) (node (lf 12953559213) (lf 1135017066924834888) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1135017065582280776) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 1099005862830047336) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005338427527) (lf 1135014320159031342) (lf 1108004269548552272) (lf 127005338427527)) (node (lf 47834058006599) (lf 918839882200645662) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 738675560435449868) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 7674728314962298044424) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 1044953870336065550) (lf 13355786375)) (node (lf 3691421747) (lf 1135017065582231619) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 8264961095818015064110) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076637231) (lf 1062939682415673380) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 95667176464518) (lf 98965710725172) (lf 1062968270321975332) (lf 95667176464518)) (node (lf 3825655861) (lf 94567664304172) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 9298023804341949300790) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 140750642962500) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139157) (lf 783720904101576748) (lf 1153049060304551992) (lf 14564139157)) (node (lf 8523341855) (lf 1008923973939626070) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 9298167936022699835476) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 140754334629998) (lf 3162371) (lf 3162371))) (node (node (lf 7046750217) (lf 963869282075697204) (lf 140753327816812) (lf 7046750217)) (node (lf 1646665) (lf 1135019264605519902) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1071941932861472780) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 1153035862943596552) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 972859992279531532) (lf 1335431)) (node (lf 15771984011) (lf 963870381587324982) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 6715425585324827770924) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1062934733740933134) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3244399) (lf 1062968269248233492) (lf 2885787659)) (node (lf 101716973740197) (lf 139646433083459) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322785372643846045710) (lf 963865983540903982) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 17248919761) (lf 1130531060959739942) (lf 17248919761) (lf 17248919761))) (node (node (lf 1220629) (lf 116561319952468) (lf 7674728331454972461094) (lf 1220629)) (node (lf 11585104751533025017898) (lf 918833289694380084) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 119311441649815) (lf 8265042170506912530496) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597305) (lf 118761215451216) (lf 7852597305) (lf 7852597305))) (node (node (lf 1843393) (lf 1008900880973979692) (lf 1098997069488488516) (lf 1843393)) (node (lf 680003) (lf 864786790262095902) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 828747552714588168) (lf 15101305041) (lf 15101305041)) (node (lf 3195149) (lf 972859992011096072) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 9002839847275296391180) (lf 2483200005)) (node (lf 846771849111306380) (lf 918841539252813888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 7822284272944942678060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 1130531059751780372) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 1062968269382451222) (lf 9887797121270128132100)) (node (lf 31339772698647) (lf 1144031964036055126) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 7379562419573154644020) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 118759605100600) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 95668450738206) (lf 1153052357631524902) (lf 47830836371475)) (node (lf 9224227824150015983770) (lf 900825488254632000) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14564384981) (lf 9371900858127027437632) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347516) (lf 138004280311912) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565637) (lf 900815593925050414) (lf 1071975471858434118) (lf 125905692565637)) (node (lf 112713432342661) (lf 1008905279020367902) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1130534357481406472) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 8707610875103090622472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 6125057700878335901710) (lf 1543577607)) (node (lf 855780147877691534) (lf 1135014321366990912) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710733) (lf 1135001672419491884) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676941) (lf 747687708499165220) (lf 15906676941) (lf 15906676941))) (node (node (lf 43432789794827) (lf 123158389325859) (lf 8560118002699601379364) (lf 43432789794827)) (node (lf 135801968418983) (lf 9664315422) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929188018558074372242) (lf 1135006070466002996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 118760410406980) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416376981) (lf 116559171977246) (lf 8707800052675719594040) (lf 12416376981)) (node (lf 16980091053) (lf 963882480107700300) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 1008918473160114252) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 140754334580840) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1035923583015338118) (lf 878301994975412276) (lf 9076861048134287851600) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 1008911876090232862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693637) (lf 828747552983023628) (lf 7315693637) (lf 7315693637)) (node (lf 3260711) (lf 9076680864566774104072) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 1153049057485979662) (lf 11208417415)) (node (lf 12282405043) (lf 112161125417036) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 7527136368864564609070) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 1107975678689460260) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059469) (lf 100065222352950) (lf 140751985213476) (lf 114908697059469)) (node (lf 466999) (lf 1135001673762045996) (lf 466999) (lf 466999)) (node (lf 134705007206549) (lf 9298059833138968330294) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826975031351) (lf 1130517868967493702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14564139145) (lf 878300894926897196) (lf 1153055657374416952) (lf 14564139145)) (node (lf 12819292335) (lf 1144037460319125600) (lf 12819292335) (lf 12819292335)) (node (lf 1135030266232471756) (lf 9371954913417183887446) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227907) (lf 6051162634893771505672) (lf 3227907) (lf 3227907))) (node (node (lf 3825508361) (lf 1008913530995081268) (lf 9076861061328427384936) (lf 3825508361)) (node (lf 57729796874311) (lf 139646433083422) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1130538755796418572) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 1108004264716713992) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 9076842994153359736840) (lf 155653)) (node (lf 860169) (lf 1144013269854871604) (lf 1153056760912593012) (lf 860169)) (node (lf 57729259970569) (lf 1135024762163740702) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1130494775464869902) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989884648439812) (lf 3514795) (lf 972868788909555732) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 1008918473160097827) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 9298023799943902789678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 1130504672680280102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114908697043081) (lf 109960827043907) (lf 9003074047650059616292) (lf 114908697043081)) (node (lf 106115288719541) (lf 900815592649981998) (lf 106115288719541) (lf 106115288719541)) (node (lf 9002984002601856041108) (lf 8265096208204882935862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310323383) (lf 1130531063107223622) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 19059081228) (lf 878307491996762156) (lf 9076689904751377694788) (lf 19059081228)) (node (lf 1441187619047702584) (lf 864785690750451742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 698134917183275016) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 8559919828922833928200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3162439) (lf 8707601870102859120652) (lf 1335443)) (node (lf 7315234859) (lf 1135007169977434147) (lf 7315234859) (lf 7315234859)) (node (lf 119311039013061) (lf 7822230229749414133804) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241481) (lf 140754333843470) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 3359091) (lf 1153055654958497812) (lf 13624254603)) (node (lf 103915996881045) (lf 1008922877850550356) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750412365) (lf 8265105211006091182126) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753462198480) (lf 1098969578946330662) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5704687637) (lf 123154966773827) (lf 972891879862042662) (lf 5704687637)) (node (lf 2056381) (lf 1135006071808557108) (lf 2056381) (lf 2056381)) (node (lf 135804653068487) (lf 7896125303430559924288) (lf 135804653068487) (lf 135804653068487)) (node (lf 206715971502136) (lf 1130533262801600592) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 352291) (lf 1135014320024813612) (lf 1153049061109858372) (lf 352291)) (node (lf 1613893) (lf 963865983540641822) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 1130512367248523272) (lf 17248821457) (lf 17248821457)) (node (lf 3244303) (lf 972867688592605192) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3457359) (lf 972886380558991372) (lf 11074084997)) (node (lf 1062952877763625100) (lf 954870336271843392) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 7527172396562072010796) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 738675561106538518) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112709673787525) (lf 3383707) (lf 6789149506826970382372) (lf 112709673787525)) (node (lf 93694038668630720082395158) (lf 1144037459110920259) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 8265006135112823734324) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 1130533261190987832) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777044238822162438) (lf 107214463729694) (lf 8560172056890246201400) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 1008911879311720512) (lf 4094074925) (lf 4094074925)) (node (lf 15101272277) (lf 9371954901322555981888) (lf 15101272277) (lf 15101272277)) (node (lf 9445872513899808129212) (lf 17181638811) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1026919682161262724) (lf 954870335063883822) (lf 1153051260267364422) (lf 1026919682161262724)) (node (lf 125907840311429) (lf 918834384642424862) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892547) (lf 140747891343368) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 7674674271766769500168) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 1153012773601722382) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 918844280247222307) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124497688531386436) (lf 9371954890327439704108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127590605) (lf 882795697320525860) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961593105863866925062) (lf 94568939913260) (lf 972885282657959972) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 139647641436190) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531287650685304900) (lf 9372080995515052818484) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9298262528114529304756) (lf 1062957274601717828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14563860617) (lf 123158389325854) (lf 1062968271664152632) (lf 14563860617)) (node (lf 4362592287) (lf 117657408553038) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 1008922871206674510) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 1108015261108060268) (lf 17249067233) (lf 17249067233))) (node (node (lf 2617548809) (lf 900827139937992756) (lf 1062977069904658536) (lf 2617548809)) (node (lf 118210990497927) (lf 954873077803057182) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 936833944040112140) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 9076689871766028861448) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3522875) (lf 1153051256106614792) (lf 1106053)) (node (lf 3154468875) (lf 864791188510081078) (lf 3154468875) (lf 3154468875)) (node (lf 12101532526851584983048) (lf 6641611587432091074604) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577798375) (lf 1130511268139532302) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731907717) (lf 3309923) (lf 7674728321559367811092) (lf 9731907717)) (node (lf 64325255864357) (lf 1135019269370642508) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 7822320302841473335342) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936173) (lf 1130512369261789222) (lf 17248936173) (lf 17248936173))) (node (node (lf 1543675923) (lf 112163273441356) (lf 7674674288259443916838) (lf 1543675923)) (node (lf 105565532897460) (lf 963865987433283630) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426781003799) (lf 9298167919530025418806) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050111280365750) (lf 1098987171132375110) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 34636696838159) (lf 918841537910636588) (lf 8707800059272789360708) (lf 34636696838159)) (node (lf 17248559293) (lf 954857684640038942) (lf 17248559293) (lf 17248559293)) (node (lf 23623114832) (lf 698139315229851656) (lf 23623114832) (lf 23623114832)) (node (lf 3514795) (lf 8559928836122088685576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3293511) (lf 8560036924712169029644) (lf 872488965)) (node (lf 7315234829) (lf 1144014369366499382) (lf 7315234829) (lf 7315234829)) (node (lf 119310502109321) (lf 7084369473998944649260) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742795) (lf 1130504671472320532) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 972868789043773462) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 1144030862041055299) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1513254010252525640) (lf 9372080992216517935150) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7986913395) (lf 140754334040102) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925125) (lf 138548129792067) (lf 1062968270456193062) (lf 12147925125)) (node (lf 2056383) (lf 918834389206007862) (lf 2056383) (lf 2056383)) (node (lf 8191327264458147414166) (lf 954868679756595264) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 1098992668690514000) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 878300895061114926) (lf 8560226107782356140102) (lf 1400995)) (node (lf 46734412128261) (lf 819754091852234782) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 118756383612936) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 1153011673687425032) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 1062968268711362572) (lf 13221601413)) (node (lf 3154436111) (lf 963877535526600768) (lf 3154436111) (lf 3154436111)) (node (lf 15772262603) (lf 7896125292435443646508) (lf 15772262603) (lf 15772262603)) (node (lf 16980484331) (lf 1130512368188047382) (lf 16980484331) (lf 16980484331))) (node (node (lf 918813498284261508) (lf 3506559) (lf 8707610890496253411364) (lf 918813498284261508)) (node (lf 93696104730989123407757334) (lf 94567664025630) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839151123) (lf 900818886755680308) (lf 5839151123) (lf 5839151123)) (node (lf 68727329169461) (lf 1130538758749208632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 105557411520542) (lf 972886383511781432) (lf 14429642887)) (node (lf 8389107757) (lf 109960827093064) (lf 8389107757) (lf 8389107757)) (node (lf 1007691) (lf 9371864833728054919240) (lf 1007691) (lf 1007691)) (node (lf 1720444884832141374) (lf 1130533264412213352) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88859811120685952352403462) (lf 1008913530592428078) (lf 1062968273274765392) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1135007169977434142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1130481581190922252) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 9076626821371245559816) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 972886380693209102) (lf 9597689991)) (node (lf 532525) (lf 954873085252239432) (lf 532525) (lf 532525)) (node (lf 114912724082885) (lf 819750794927980590) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 138003206144036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783705509597364358) (lf 95667175841838) (lf 1153030367264423972) (lf 783705509597364358)) (node (lf 9076653868811560468630) (lf 864785696119324716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 7822284278442500816950) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896983) (lf 1098986071620747332) (lf 7986896983) (lf 7986896983))) (node (node (lf 1777813) (lf 139648916504606) (lf 140751985377336) (lf 1777813)) (node (lf 8523341879) (lf 1008922874427998292) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 1144037459110920270) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249050817) (lf 1099009161364930670) (lf 17249050817) (lf 17249050817))) (node (node (lf 860199) (lf 954862082686738484) (lf 140753059381352) (lf 860199)) (node (lf 1035937878814244998) (lf 112155421147166) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 1130531059214909452) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 8707800026287440527368) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 7305577262904345001996) (lf 1597573)) (node (lf 15772000427) (lf 954863182198366262) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 783720898397323308) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1130517865209397262) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3244397) (lf 972891878654083092) (lf 900799099506311300)) (node (lf 93091568025198314593337380) (lf 123151745400899) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197556239) (lf 7896125293534955274286) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248936145) (lf 118758396878886) (lf 17248936145) (lf 17248936145))) (node (node (lf 5570224147) (lf 13087408206) (lf 9002839861568947552294) (lf 5570224147)) (node (lf 516147) (lf 819754097892048948) (lf 516147) (lf 516147)) (node (lf 1540295949585891350) (lf 900825483825446976) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986913385) (lf 140750776918086) (lf 7986913385) (lf 7986913385))) (node (node (lf 1288063580368977934) (lf 963877534184423468) (lf 1044953873959944260) (lf 1288063580368977934)) (node (lf 565315) (lf 1144008871808172062) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 1130493675550572552) (lf 17248821471) (lf 17248821471)) (node (lf 3211529) (lf 7674512142180183867400) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 7674674273965792755724) (lf 1409392645)) (node (lf 130304812884133) (lf 918839882200645667) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 7379562415175108132908) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 118757658886164) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005381) (lf 3375485) (lf 972891878788300822) (lf 3020005381)) (node (lf 9002857885867424645268) (lf 1135024764781297750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912724066449) (lf 8264961099116549947444) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577896691) (lf 1130512370469748792) (lf 16577896691) (lf 16577896691))) (node (node (lf 954862087049461892) (lf 94568939094046) (lf 9003056034351061729318) (lf 954862087049461892)) (node (lf 1400987) (lf 1008906381753581622) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 1144019866924728384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 140751448006736) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 864786790262095907) (lf 1153035867104346182) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 98961281417246) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1062934733338279944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211543) (lf 7674593206973476683784) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7231862348606289805445) (lf 3277139) (lf 9076861010750892507148) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 1135012667535654947) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 954857684640317484) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1062934734277804054) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401540) (lf 109964249595939) (lf 7305739405685070168100) (lf 918828891648401540)) (node (lf 135802102669479) (lf 105562780467230) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 9298077846437966217268) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 1130512371275055172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870385950048390) (lf 109964249595934) (lf 1153030368606601272) (lf 963870385950048390)) (node (lf 16980123837) (lf 1144024266179592264) (lf 16980123837) (lf 16980123837)) (node (lf 1810635) (lf 1144024264971239496) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 1130537662458789992) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875298439) (lf 1144009973803499566) (lf 140751985573968) (lf 127005875298439)) (node (lf 56630687948871) (lf 105558351282206) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315726437) (lf 1130493675819008012) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 972885280778911752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 1062968268845580302) (lf 10134610055)) (node (lf 3557187603) (lf 1135017070347386952) (lf 3557187603) (lf 3557187603)) (node (lf 114912724033677) (lf 9297978763947629002798) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 1130533259848810532) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95667109314694) (lf 107214464483380) (lf 1071975469576732708) (lf 95667109314694)) (node (lf 3825655861) (lf 954857688666898476) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 9371810780636921724982) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 140750642700356) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515657) (lf 878297596391964716) (lf 9076861034940148318264) (lf 1515657)) (node (lf 12953575607) (lf 1135024763506229334) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 9371954912317672259668) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 1130538762775740532) (lf 3187075) (lf 3187075))) (node (node (lf 466981) (lf 1008905279020367907) (lf 1108019663248212084) (lf 466981)) (node (lf 44535120453701) (lf 1144026463994478622) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1130534357749841932) (lf 16443547813) (lf 16443547813)) (node (lf 3375413) (lf 1044953869933412360) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 6125057699778824273932) (lf 1597575)) (node (lf 8633859947400709554314) (lf 963877534855512118) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 7084360466799689891884) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3285391) (lf 1071975468502990868) (lf 5033271307)) (node (lf 99517816152213) (lf 139651063988302) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920481182758551566) (lf 1008901980485697582) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17248886993) (lf 1062940781927301158) (lf 17248886993) (lf 17248886993))) (node (node (lf 3556941843) (lf 117657408552995) (lf 972885282792177702) (lf 3556941843)) (node (lf 1564861) (lf 98965710815284) (lf 1564861) (lf 1564861)) (node (lf 135804250415255) (lf 9298059838636526469184) (lf 135804250415255) (lf 135804250415255)) (node (lf 206716105818216) (lf 138003206504528) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 15033958544) (lf 1008913530458210348) (lf 1108004268743245892) (lf 15033958544)) (node (lf 1614019) (lf 900815587817930782) (lf 1614019) (lf 1614019)) (node (lf 17248821469) (lf 1130504670667014152) (lf 17248821469) (lf 17248821469)) (node (lf 3244301) (lf 8559964864919107715080) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 9076626823570268815372) (lf 4630683653)) (node (lf 1062952877763674276) (lf 105558351282211) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 7896071249239915102252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 1062934734143586324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743115) (lf 3473789) (lf 1071975468637208598) (lf 95117487743115)) (node (lf 65424767508519) (lf 1144031961552699459) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085524113) (lf 7527136372163099492404) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 138003206307896) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650327047) (lf 95662008287262) (lf 1153055656166457382) (lf 30238650327047)) (node (lf 4362575925) (lf 918839886764146752) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 8265105220901695832128) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 129756868862060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229436549) (lf 918829992434565166) (lf 1098997069622706246) (lf 125906229436549)) (node (lf 125908377215173) (lf 1135006070465789982) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1098963530357309448) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 9002758780282980319240) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 972867688995258382) (lf 2617319431)) (node (lf 1071961176664260774) (lf 1144019866924613667) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 1144008871808450604) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 1130494776941264932) (lf 15906676909) (lf 15906676909))) (node (node (lf 25840603750407) (lf 10939924510) (lf 8707691955289546227748) (lf 25840603750407)) (node (lf 105015642742935) (lf 116557896908830) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 118760410144836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237129) (lf 116561319460894) (lf 8781587028970692018232) (lf 1237129)) (node (lf 1135012671898681516) (lf 1008918476381487180) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1827019) (lf 8265096220299510841420) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 1071986464089030764) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981061849222) (lf 864790088797028387) (lf 1153051260938453072) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 1135012667535654942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 1130504670935449612) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 1153029265873731592) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 9076861011850404134926) (lf 13355901063)) (node (lf 12148170899) (lf 112163272900684) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 864786791201767470) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943791) (lf 140748495478820) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956873) (lf 105562780467235) (lf 8707908128071660404772) (lf 9731956873)) (node (lf 4362543157) (lf 1144008873016803372) (lf 4362543157) (lf 4362543157)) (node (lf 134704470204565) (lf 9371846809433940754486) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 118760544624710) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 972878684649324680) (lf 819749701120606252) (lf 1153056756886061112) (lf 972878684649324680)) (node (lf 17114325175) (lf 1144052853481914492) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 9372081019704308629600) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 6124949611188743929864) (lf 3260675) (lf 3260675))) (node (node (lf 7046897701) (lf 1135006073083625524) (lf 1153055660595642472) (lf 7046897701)) (node (lf 44535120453641) (lf 1008922871206674462) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 140754333827084) (lf 7047274567) (lf 7047274567)) (node (lf 3522869) (lf 140751984984072) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90119) (lf 3391803) (lf 1153049057083326472) (lf 90119)) (node (lf 7046897673) (lf 1144021519816441908) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874249) (lf 1135030259721961502) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 828747553117241358) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907719) (lf 3539297) (lf 972878684514353172) (lf 9731907719)) (node (lf 1482805) (lf 1008918477656555596) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 9371810776238875213870) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773452463) (lf 882796796832153638) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940557) (lf 109964250185800) (lf 9076861023945032040484) (lf 14026940557)) (node (lf 12416639157) (lf 918829991159496750) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 9298113876334496874550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310192311) (lf 1062958374113345606) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 19059408916) (lf 900827139401121836) (lf 1153030369411907652) (lf 19059408916)) (node (lf 12953575609) (lf 900814488306286622) (lf 12953575609) (lf 12953575609)) (node (lf 23623114832) (lf 1130480481410842632) (lf 23623114832) (lf 23623114832)) (node (lf 3416479) (lf 1152998479547695112) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3211591) (lf 8781388846397831544844) (lf 1597587)) (node (lf 59926403964941) (lf 1135007169977540662) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 8264952087519248678956) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108541542600) (lf 1130493676355878932) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 3252619) (lf 972867689532129302) (lf 11476787339)) (node (lf 134702859460757) (lf 1135023665269669972) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412361) (lf 9298122879135705120814) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753462165712) (lf 1130537658029604902) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10182981059645083369476) (lf 123158389719136) (lf 8560226090190170095654) (lf 10182981059645083369476)) (node (lf 1564851) (lf 1144013271063314484) (lf 1564851) (lf 1564851)) (node (lf 122609976533143) (lf 8265060184905422045248) (lf 122609976533143) (lf 122609976533143)) (node (lf 1024123) (lf 1071971070926241872) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 1144008871808172067) (lf 1153051260133146692) (lf 417827)) (node (lf 46734412161093) (lf 1008901980485435422) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 936833943771676680) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326223) (lf 8560027915313891016712) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 972891878117212172) (lf 13221568645)) (node (lf 1433647) (lf 963875879145439267) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 900814488709169196) (lf 5302231115) (lf 5302231115)) (node (lf 59930162339885) (lf 1130494776001740822) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112711552868493) (lf 3408255) (lf 7305658340891777351716) (lf 112711552868493)) (node (lf 93696104730989123407855654) (lf 1144037463741677664) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 9298023803242437673012) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 1071957876786708536) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282159251) (lf 100066497314846) (lf 8707746009480191049784) (lf 12282159251)) (node (lf 499765) (lf 1135012668878323776) (lf 499765) (lf 499765)) (node (lf 14564368585) (lf 9372081002112122585152) (lf 14564368585) (lf 14564368585)) (node (lf 9335178535360133824700) (lf 17181638779) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 963877534318641198) (lf 9076870049835984470086) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 100060793061406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 140746616168456) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 972878683709046792) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 972878684111699982) (lf 2617434119)) (node (lf 385069) (lf 918844288233209928) (lf 385069) (lf 385069)) (node (lf 12248998395249496195084) (lf 7084360467899201519662) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127590573) (lf 891802896575283236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105864873598982) (lf 94567664214060) (lf 972886382169604132) (lf 9961593105864873598982)) (node (lf 9076653869361651925142) (lf 783720902826508332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531287650685304852) (lf 7379562420672666271798) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1135041811574325428) (lf 1130533261996294212) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14564139159) (lf 138549404860446) (lf 1071975470918910008) (lf 14564139159)) (node (lf 8523358271) (lf 123154966773838) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 1008923970718318670) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 1130538762238869612) (lf 17249067201) (lf 17249067201))) (node (node (lf 7046750245) (lf 918833285130780707) (lf 1071984269159415912) (lf 7046750245)) (node (lf 127008023044231) (lf 1008916274136809502) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 1130517865075179532) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 1153030365385375752) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1153055654153191432) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 878307492667850806) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532530700077023240) (lf 6715398563727063498796) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257863) (lf 891797947900542990) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 3342691) (lf 972885281584218132) (lf 110510650499205)) (node (lf 64325255864341) (lf 1144026468625399884) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806735) (lf 9298059828740921819182) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960209) (lf 936839992360697894) (lf 16040960209) (lf 16040960209))) (node (node (lf 3422724115) (lf 9664315427) (lf 972878685722312742) (lf 3422724115)) (node (lf 516157) (lf 1008901983707070510) (lf 516157) (lf 516157)) (node (lf 65426780905495) (lf 9371954895824997842998) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280234678) (lf 1130537660177088582) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 157232243326990) (lf 94568939372588) (lf 9002947964452679057476) (lf 157232243326990)) (node (lf 17248559289) (lf 963864884028997662) (lf 17248559289) (lf 17248559289)) (node (lf 23623114832) (lf 698140414741495816) (lf 23623114832) (lf 23623114832)) (node (lf 3547567) (lf 1152999579059339272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1153012773467504652) (lf 1409359877)) (node (lf 59926403915789) (lf 1144021519950659638) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 819749695416352812) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 891797948303196180) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3506553) (lf 972878684648570902) (lf 1155085)) (node (lf 9002857885867424759956) (lf 1144030866671910996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1513262256791060552) (lf 7084369478396991160372) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986896979) (lf 882806692436803640) (lf 7986896979) (lf 7986896979))) (node (node (lf 14295408773) (lf 138551552508028) (lf 1071975469710950438) (lf 14295408773)) (node (lf 1466539) (lf 100065222443062) (lf 1466539) (lf 1466539)) (node (lf 9076798002144061571222) (lf 963875879145553984) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089211) (lf 1130537660848177232) (lf 2089211) (lf 2089211))) (node (node (lf 1466531) (lf 819750793317302307) (lf 8707800060372300988486) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 864790088797028382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 138003205914632) (lf 827427) (lf 827427)) (node (lf 3293461) (lf 6789149491433807593480) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3342673) (lf 1098997065730392076) (lf 11074183301)) (node (lf 7449468967) (lf 1008911876090232867) (lf 7449468967) (lf 7449468967)) (node (lf 13758980235) (lf 8265060173910305767468) (lf 13758980235) (lf 13758980235)) (node (lf 15906726093) (lf 118757658902550) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 9002758795676143108132) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 95667175669790) (lf 101717107957927) (lf 101717107957927)) (node (lf 102158438002440724053245970) (lf 9298059832039456702516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 140749837393976) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 105564055535646) (lf 8560181064089500958776) (lf 14429905047)) (node (lf 1024061) (lf 954873081829687368) (lf 1024061) (lf 1024061)) (node (lf 190223699558474) (lf 954873077803106376) (lf 190223699558474) (lf 190223699558474)) (node (lf 1720444884832075838) (lf 1071984265065775208) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 100617059360903) (lf 1135002771930857507) (lf 1071975472529522768) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 1144014369366392862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 698139315498287116) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 1153022668803866632) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1153030365788028942) (lf 10134560903)) (node (lf 167130062766124) (lf 963880284506996808) (lf 167130062766124) (lf 167130062766124)) (node (lf 130305886871749) (lf 7822239238048180518958) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1044925283906158628) (lf 1957999) (lf 1957999))) (node (node (lf 79174434898054) (lf 107214061830190) (lf 972891879727824932) (lf 79174434898054)) (node (lf 1515577) (lf 900814493138354220) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 7896071254737473241142) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 1130537660042870852) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416360585) (lf 139646432993310) (lf 8707908139066776682552) (lf 12416360585)) (node (lf 4228243487) (lf 1135023663994601556) (lf 4228243487) (lf 4228243487)) (node (lf 15101305045) (lf 1144052852273938510) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 1130537662861443182) (lf 17248821441) (lf 17248821441))) (node (node (lf 3825524745) (lf 954870335466537012) (lf 1071986468182671468) (lf 3825524745)) (node (lf 8486466154191170060422) (lf 963882476215304222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 1062934733606715404) (lf 15906676933) (lf 15906676933)) (node (lf 3195187) (lf 8781587002582412951560) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 7674512144379207122956) (lf 1138823)) (node (lf 11745452171) (lf 954870335600754742) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 7895990184446622285868) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1044920335231418382) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3309933) (lf 1153035863748902932) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 123158389325902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028197523471) (lf 8265060175009817395246) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919785) (lf 138003206160422) (lf 17248919785) (lf 17248919785))) (node (node (lf 12013707411) (lf 116559172468820) (lf 9076626837863919976486) (lf 12013707411)) (node (lf 1007679) (lf 864790094165835828) (lf 1007679) (lf 1007679)) (node (lf 1540295949585793046) (lf 7822320312737077985344) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 7986913337) (lf 140754334302278) (lf 7986913337) (lf 7986913337))) (node (node (lf 1581201) (lf 1008900880973791267) (lf 1062968272469459012) (lf 1581201)) (node (lf 581699) (lf 810743593928343582) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 747682759421771784) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 972878683977482252) (lf 2483134469)) (node (lf 130303739076749) (lf 918839888039215168) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 7527136367765052981292) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 138003206012948) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167489029) (lf 3391869) (lf 9002947939163911618582) (lf 5167489029)) (node (lf 1499191) (lf 1135024762163740739) (lf 1499191) (lf 1499191)) (node (lf 15101206733) (lf 9297978767246163886132) (lf 15101206733) (lf 15101206733)) (node (lf 16443662547) (lf 936849887965347896) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 107213926793246) (lf 1153049059096592422) (lf 1237015)) (node (lf 2056363) (lf 1135007171320184886) (lf 2056363) (lf 2056363)) (node (lf 123709622509781) (lf 8265096213702441074752) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711436586065756220) (lf 140754334384208) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 99517413499013) (lf 864786796906020910) (lf 1044953874094161990) (lf 99517413499013)) (node (lf 117111747322053) (lf 954862082686615582) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1130533257969762312) (lf 1892581) (lf 1892581)) (node (lf 3277079) (lf 972868788104249352) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3293523) (lf 1153051256375050252) (lf 1105927)) (node (lf 131404458746023) (lf 1135012670153392192) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 963864884029276204) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 1071941933532561430) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 13086867491) (lf 7674674287159932289060) (lf 1171471)) (node (lf 135802102669463) (lf 109960827043870) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 9371864822732938641460) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 936856485035114564) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237141) (lf 112163272884254) (lf 972891881070002232) (lf 1237141)) (node (lf 12685058221) (lf 112159850348620) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 9298167929425630068808) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 1108013062084804712) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 819750800901554310) (lf 1144021519413788718) (lf 9076843033735778336848) (lf 819750800901554310)) (node (lf 47834057990151) (lf 954868679756480542) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 747682759690207244) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 8560172030501967134728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 1071975468100337678) (lf 11208351879)) (node (lf 7717953587) (lf 1144024264971190339) (lf 7717953587) (lf 7717953587)) (node (lf 130306960629957) (lf 9371765740242601426990) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438094895) (lf 1071946881670430756) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724190736521) (lf 100065222246435) (lf 1098997067341004836) (lf 79724190736521)) (node (lf 4362543159) (lf 963864887921655852) (lf 4362543159) (lf 4362543159)) (node (lf 134705007206597) (lf 900819986267308086) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260759) (lf 140754334285892) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1777801) (lf 810742494416699427) (lf 1153051259327840312) (lf 1777801)) (node (lf 12953575599) (lf 1144031962760986710) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 9372081013107238862932) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 140754334679156) (lf 3195139) (lf 3195139))) (node (node (lf 303113) (lf 1008905283517022260) (lf 140753864687732) (lf 303113)) (node (lf 57729259987013) (lf 123151745400862) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1098963530625744908) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 1062968268442927112) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 7305649320498383061004) (lf 1204363)) (node (lf 1417261) (lf 1008906378532012067) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 7379508371979579588652) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1130534357884059662) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 3309935) (lf 1098997066267262996) (lf 5033287691)) (node (lf 134702322573477) (lf 963886874261880899) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920480632667160590) (lf 1135002771931119662) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153052362330144976) (lf 1130533259983028262) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5704425491) (lf 117657408553027) (lf 1153029267886997542) (lf 5704425491)) (node (lf 1548467) (lf 954862086713409588) (lf 1548467) (lf 1548467)) (node (lf 135804116164807) (lf 9371846814931498893376) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825528) (lf 1044949473161969744) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1335331) (lf 1135001672419213347) (lf 140751985475652) (lf 1335331)) (node (lf 1630403) (lf 918829986595848222) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 882790748243132424) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293453) (lf 6125057697579801018376) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3539277) (lf 1153022669072302092) (lf 4630814725)) (node (lf 1062944631225090188) (lf 107215269249088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 8265006130714777223212) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 1130533258775068692) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 3506557) (lf 1098997066401480726) (lf 112709673787531)) (node (lf 65424767508503) (lf 1144031966183538774) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 864790089736650804) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 1044936279022436408) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 107214061027358) (lf 7305793459875714990136) (lf 47830836371463)) (node (lf 4362575917) (lf 105562780581952) (lf 4362575917) (lf 4362575917)) (node (lf 15101272279) (lf 9298122889031309770816) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131228) (lf 138004548747372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 810742502000967812) (lf 918841538044854318) (lf 140751985492038) (lf 810742502000967812)) (node (lf 117111478853765) (lf 1144013269854748702) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 1130537656016338952) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 1153012773199069192) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 8781388847497343172622) (lf 4764803079)) (node (lf 1071952929991475342) (lf 1144019869408149568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 8265096202707324796972) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 828752501791981604) (lf 16980484301) (lf 16980484301))) (node (node (lf 43432789794823) (lf 9664225310) (lf 9002839860469435924516) (lf 43432789794823)) (node (lf 135802505322663) (lf 117657408552990) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 8265105214304626065460) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980596) (lf 138003206406212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1515671) (lf 117653516083230) (lf 9076734934150581715000) (lf 1515671)) (node (lf 1564735) (lf 1135019265948090444) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 8265105227498765598796) (lf 2056415) (lf 2056415)) (node (lf 17249067261) (lf 1130534364192292972) (lf 17249067261) (lf 17249067261))) (node (node (lf 8486322024707295297670) (lf 864790095440904244) (lf 9076897076931306881104) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 1144019866924613662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 882790748511567884) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7674737322161552801800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1153052356020912142) (lf 13356032135)) (node (lf 16308936883) (lf 954875284275494988) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 7822284274044454305838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 140748495216676) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059465) (lf 105564056191040) (lf 9003056033251550101540) (lf 114908697059465)) (node (lf 4362543157) (lf 810743600102408238) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406084) (lf 8265060179407863906358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310421687) (lf 118760544362566) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 878301994438541356) (lf 7674737355146901635140) (lf 1269907)) (node (lf 17114325167) (lf 783720896249823262) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 85221278965768) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 7231754255613330292744) (lf 3293443) (lf 3293443))) (node (node (lf 7046733833) (lf 1135006070465912884) (lf 1153056760107286632) (lf 7046733833)) (node (lf 57729259986953) (lf 1135023662652096542) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1130485979371716622) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 8707908112678497615880) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p39337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96a9c0c61126ff10bc9b3537d828a20743d9c8b10f654dce1ce804d26e54dee315864aa6f305e48775377821a05129bac5c50b8e00a29b9c47b079511e623c84710ad94dc628f856ca6df0124066536d85b60b7c19d488b9166222c2da41dd835607729b5c79501094da6307841526cf17a43135365903e02129b1c82d0cf221e444f5361849e19e29afc2d503b94d5e1ce93568e7b1ad439e86dca6bb1eec3e352f584320cea40fd2f5103d4d5e0289356a6b7184495b535990fa16229abc42b07994d56028817ca6a7003400e85f309e20f329a8c55d08f94b9e2e486888a670e7c20b92e68a6314c42ad8532a52301fc948534f8a764d36268852ea6971ad42f985d0a68f4d1c0a253498be613c49744889873a22229a3c7b710554d16303850f07bd0bae30c807307dd0ba6174832705d5033e02080f7019d4d0e2f38626a683018404c800aa67f1b7413f86e08f4b229c3d243e9873e0fa23edc7db0f6f22743db42b580f20fb2158c2b5063e0ac299ec72906e61d3499dd215032149b603f926ca67314641f45337a66e331c1a68c1ca66f0d0c19e833f18514cd62ab855106fa1d62373c1a9009606fa370c6e70b761b82999c8bd0fcb228c3f253318d8e1b2469c532f8bee071a277c4ef0ad94cb605080caa6571ad436f53298d6a17cc36f532786f60b8a992c5cf00514c8e99191caa06f40dc827d04f0e36412a991d1d10e36455a067c0a1019d4c86397872d0ee11c4e35a86e28e1f1c3c2e18712a63f0ddc944531d873a15bc2b883cea637233c406c31b1036203298cc2c9262f2324401c8ad10054c5630987530e194c4e386870b05c214b216bc2d70a594c4605080cca61f0604066530d89a61af2985c0a101dd4c260d6821300514c1e00d85d0a60b18241eec39707b947d68fa871b22d54c0e1cb806b07bd4c0613d833aa5ff1c5c8b152fd8356185c2e852fb864615b297cc24d16114bde97b8b250d8a2c7a97bc6c70d922dba97ac8b30f291fa645387e8a5e74b944244825904a22c43c948c39186231442d52b580324ad2978c21104b5390e765828b1c854bbe09286c51c854bb627292eb9176217e456885ea5d30e7421692e7808e0f3245bc5d10e621ae42b64787916e1e1c809c87d0b1522ae45d87210f131e2445543b1872a0ec201bc037007e404a1ecc39707b14b964588824a5c715642b5847e8d6f1cc435b52e1872a175c20083b08d6f1adc2b652df8db21d0a06ac44708cd0346068800f01a94b762ba83b708fd4b6e39785810e0e1d6296cc75705aa098a96bc36f01c2064a96ac6d50d9e17423a5c7290de21d2a969c34d0c921ce23b4c883110a205a3a2c72f06f215fc3b487590c260d542b987450c6a4b1a968c57f0e5e1da4967c3790eb54b3628a92cba4c61f22964c5790e894b1e39687430e8a1ad42f685d0a58b06a402285f505460712961c05107911de600587790eed4b0631d845287e301f41f852bf8b1a1d3c95ed21310f50fc61cf85290c320fc295dc37f0eb94ae62f483c6a56f06ac16981dc8f5f0df43ab47818f021eba27bc4ed09ee15b212ac5850339029e053825501d94ad600f80eea5670a0c19d52b18aea120a957c27b05c94ab68ab91cb0e32474a3aec72f0eb90fae1cf83eaa5570e740d4805300514aa6268856ca54f17bc23b83ce8f5722cc3d552a586a2067270ece1f1c3a15b2951c5f700a60f2a411c87910451f4e45987d2a5431ad438843eb8a3610641f5529f88361ec6307929a822f045c19d47858f0a1ec2056c1810159499605480ee8f8b49943e2529d873e0faa94dc39f07d94a6630e825ca5230e7c948529786420982946d28d0f894a563378260a527126c910c78b0f951e463c887c4908b488442241df8e5e077c30b861b0eb94a4630e83eca51f186c0ee528d918a21ea945c12b025e00a2944c21104c14a1e2ba85009083126c3c88840a50b0e7c1f85283a4ce1632940c39f0c3a0fc293fc1ab0c3a077a93ec571096211fa93dc4d10a0d49e6410879d914e1e7293bc8c510811eb644e87ac912b229c44a52758d6a1b723fec57108fd1e3e3c787fca4e715cc1ac92718e5a1d12937c8b3103d49b630e81dca4d721ec432c8c510c949a63dd887c8f171e2c42247918f2221ec2c65267a43a21f2932c8c5116921ae442886aa4c71e24434526186a6490a92fc7f9115a1ef23abc72f0ead49760c080eea4b70d9c1b88c78a4b31fe445688baa4af084412e52558b6e1c32929c78d117d4946057863f2485493e309870ca49b0dcc5e1524ba42622d2924d21d24730d1c91c524785da0cbc1325245835a06bc19d5243842209023eac7d511622072920c44f0ad948fe396835b0cd61d1a39bc7270e6d48f60368095001e03ba91dc07501dd48e639386c70e6d48de1b09222a46b48941c2523390261eee45c87ba8fef22e43fb523187420e8c2b6522f898e139a916c4c70a2948ae08d86bf0a0548a613d922784220d5c19d5225a43a204a911c273059122262f983cc81e722c43ea40f181e2005c07948198f1e20623bac775111216d2910c8a31195487e2688502a43b22e445b521b80da03ba90cc811242f23143e25215919a1f3644287cca42723144615211815e0902907c35704791f0646188c510211e363c687c0a41b0d040c3520b86ca0642904c44d08f9481e31e83350ad9) (ReplayFast.packedGroup 6 0x108421190f080c7018c97f50c7914a481a417c5db013200e411680bb24f20ec2031c1772192038c1f990c702ea3e8c1cb8177115a10bc30493ad21a6209c415882f0f6e1f7c03150c781c605d44568423218d434e0f490d280c7018c0d1817502ba05a486c90a721060aec086803d039a4e743bc53c789ba00f41d953c582ee10e29e1c5730e7d4f0642987b8a77f15bc28053bd8d6a21ca9ddc57108f94bce97984aca40f00e490353b98bbe0eca9dbc31d05d9223e44780e4a76b011c9d9c5e907954b46306862681c705dc0718041020605d497092d0a763143c87c53af9936050463652e180e2025282ec1ab0c2e07740148281023122b645690db03da4312071c17701c529a62718d4a917316a41d8488f8f4a1dea071d05d1f46038c447815d11724b840b490a700c2439c872902121060e5c24680390132117c0868a68a74b15d49c9c5011163158c23f48a5909a2082447c8a500e6223c872840121e1038e0bb905d02ee4e4c458815d02d24e9481090a72106038c9c090c8a74b4e4c97090e694d329a43bc884b09594e4e0bb88b982ea22e486c537fa7260f729a5c0990ef14d1627e8888a62701cc94e52ff82ee4172970c073111d22c6458938102ee05d496852df8c1a4dfa968d0d903d24322458cfa325a201cc45852d9889e02b2734ce671cd215b2969c7b70015491e1bd9246a5a33e8c94e88b182ee22c2854c2bb057a42a286ac3b10b520f72863d0c703d24352462c8c521a948de2fe83dc909f1f7c427428984460a243f7520788be4b82865c5ef0795417e1bd82e4918b080c87448b9840643c2459c48d0916417a458d0e707f643c2456c20303d2432a453c61703b5229687383f521c9228e3d6800a913b18741f7488f8c1e0fba446c61b26252216036929a81cf018c073488386fa4b620efc1ab03bd21e6399920690ef0e749d24875873a4d2a438c397268921be38a92fe90c31c9c96948598e5a4b7a3a2c74525a1035625280d48e771c9c39d41b5834206d21d7c395075d0ed61ca83b490370bc491b41cd834607321efc39707bd1d4639487508e9b1ca43a643db872e0f6a39cc7270e711d3e394874e8f9f206c3e747c390361f0a428c88510a1215e4428882907b2214430480f910a20f23c1c80f0f051fae40787ea900f21e440347f190f21fc23bfc8790efd20b643c882c8f3f21e43cf483b914620ea418c8a310611fe645687f8906b22e441a47ef91721fba41cc8b910711ace46286b290a7231442947ff918a1ffa3f9c89d0fe51df644e877c841f229c107484d914e2132419c8b310651fb645987ec8f3722cc3cd480991622022225c8b108951f8645887e08ee722c43b946b3914a1aca2dac88f0b69215644685b48a9f21dc2a7485390de153a428c8750a9d20d6438854e899f2164267483390a6133a404c851099d201e42b84ce8fe72154267444b9066112a3f8c83508950c6e404831a8fdf201c18d42798fe609e23f6c7ef04f11f863f682788efb1fc413c420f8fc2083a005c77d00151dee3bd800a8ee71dcc005477f8efe002a3c1c78300154eb6304806b091a0f729d5c61507d11dde0328776856b0e7c15a532f83524cba986c73126194c160359304806f00ec01b52c187424b02964c72d25914b0e1ce92c2a59f1cbc96743eb80fa0faa953c39d254d4ae61ce92b8814f01dc053411982fe046235ec7310d7908760d6821c8eab1cbc3aa47598e5e1d623adc72f0eb5076e0d581da83b306ac0ec44538742114a0e3c1a9038d07160d481c4838306a40e041c38352070a0ebc1ab03ad0f261ce83c8879f0e741e7463d8e6618f23a1c72d0e851d0639687408e7f1cb439f43ef873e0fba142c1af0509136e1d184da837f06a40df47478e5a1d1a9d4c34f0e6d0f2e1ce83ca878f0e741e3528f80f64a3a3d3c6190f4d4d6e03d935aa5b70df496d527f80fe49fa951c39d254548fe2bc923ea74f0194035905aa74b11d41e553a3865e0ca417253a1805217140ed424589a214aa11fc23f064209129cfc41725354e7606c81429017153c18d880b10e94e6e039929aa733185494d42eb88420e7c28c82eaa6e717bc9b9522986f648a2405c88510154e5e038935e8fbf203c3ef5395889e120a167c2cf067521ce3098872a51f06ac170928ea7271de4413539183560b5430d81d8a6bf06ac9af53398c324ce29b8c4e510fa217645c885c89df13e427743b3872a0eca936c359067521ce3a9870a8e7b17b439e42d383560b4a434c54f10d222b443942d385a649b29afc61b26bd228603f9280913714949b847d98fbe16d4407888e8f4f0e7c03e852907dd0f862ba850281cf093430481a3072e125c9c8889b1142229c40788290fb21e9c1f081cd0282039a9c8c49726f318ac33c48939166224a7d1d3791f451e8645887a0a6af229c44d50ef845a176c231937aa1af17a49ab4fa3a1de435c0bb8fa2a1af080486b535789e64d5a402c8c5100a0c6a071c10d006a038a9a0c6b50e151f7614784e3024d1dde301849707b90fb61cf860f08460fb2284c1ab24d9141628285530a11038e304806b03460e5c04c824d26821e0c3bf8777101e21e4459882f0fba1e8c1ef81cd0282038a1e6c39d07994e3e1ee938d81ca1e94414538b8ac61574295538984f60d441555387865e096a9c2c5d1043219f413053838642)) (q (ReplayFast.packedGroup 6 0x624a0b949aa9f317bc2f684fea9ef48d439c54f590062052a79c73329e318ec2b654ef835a06ac12d43bb89660eec22154ed8966197c2bc84d10a720edca6984ff24124b52a75c729106953a626885390a01539e10b8260a9cb0e741d0847ca9c7196432685d0a9c31b4436b85d0a9bf507c95e858aa9bb170c2db86e2a9b7110c21d860f2509536632f8484a9af49a42c554d5a4d21632a69c62329a30f8c21c54cf8ac6157429751ad8326462e946858a9fd7462c7f583f92359527e31b8452a81b5034a4f54cda67e0aaa131cfa921fa07cc866425f84c60ca412f54cba5062182a64c65f08f9531e2638852a98b1d94a61c683297952c638394b099630bfc17c8cb0a9834e8c12e54bf9032153aa5ec37f0eb552ee90e9426a973186c0ec54b789b20462a5ac35524e152ce2a9852ea963053c17354af86e61d3aa56c34503660c0414c54538236514a98dc7290de609cc98d874ca95722ac9d4529581ae4a52a54c07b03ad529e2f881c0a94b484ca0f54a384e60bd414a54a1838217d42f88746a93f192439d549d8632088414a549b888e11a2a4cc1cf264d525e3bf8854a92b1bfc38294938cba524632885d0a91f0d9ca30548d86ce1d32a45c8c1284d522636392588d9b0d243668736915f215c45748c3898e1bc427388c30e9950661b986f12832509aa32c35b28c952160619484a90f08441bf8260a90b02f401454838aba120aa40c85f088a13941d2847ea8ff17bc1e6486390a222fa3c7c2970f1e218a407c563090511964078464a8fb111c232525984e64962a3dc1c9058d49661a492590e6d51e61b581410dea0654164947790061f22a32c57328c951d62f983caa8e7185c0ec54718d060dfc12e946f80ee0982a36d2130e9d51ae0d8942ea8d3135408c54678f86218aa32c76b2899518e90e8736a8c31bc43a6545f81c20652a2ec23b28b717c40e25459869e515e31f8738a8ab134429653178de609cc0e5874d262e0b1aa29c6bf055d51460e582c6a89f01dc014544d8cc249c2a25c8570b0d51263319447818e090224ed221093951161b9874d288748540c954418c320fa2a1fd271287b18fc234543b815e18fc12054398cee1d3a92cd259052d50de92488c6908b1d3c422849ca86b0acca19c32f047950c6194823ca85f02bc11f542d815e062aa15c6f30d8a0db43a6924b275150a63628736a84f1b149d45425a4961cdaa11c37704c1508637d874ca83f0db4379874ca83b0d1405c941b824a062aa0cd24b0e99505e41d87be90d721ac46654158c324e6a407c80f117d504e2fa81c0a823114c2b6540f8c92218405c940d917a20ec234540b809e06fa855c1370dd20b9a7d9c5eb03813e6603e929c859f0dec16782649f2f42ac7cc806b00d23e5a7ccd0ab1f66019c7cc50ab80b6017402f90aaa81317aca03c045038549b637186dd04f649b2a02c57f0eb1500e03c9398a80317ac80553b989c64ee29ffc5f7084a21da853c077214d4fd62fb93f48a37146c94253e5809e4f929fec5f700a64ef29fdc1db2452077295bc07b256d0aa602785f505520712960c5410885480e02683c8a3f717dc02983cea2eb0294960402f805e45d48fd869124054fe64098384a7ef17242dc86e2a7eb014c1e653f381f24c2a9f8c5e9084e21da9a2c051268921de0268876a7df040407753ed828a142c94253e58bd64f8615081c4a40301f43d851c38bc60ec220dc60f083544e609882aea20f113431e505584f60b9a805c42b0c4d3d963078415268500be90093e1201600bc8ba91fb220e470c82a804b1ec9441e1f993e1201607ac0fb9139220e47c630891db8bd6189a8e1d17523f600349f0900b03d607dc89c91070c2217ac8e191db23e210c431351c3a7c2402c83e93e52385106e20d82b4a7d7183c9f4c41f0c4d4f963d8841f23e145d69f082052015428e30e81daa0fb180c02f802d09163d9e41283dc805f4f84805802f1ecb07dc883477780b21dda017d3e120163d948ba802f03d644e27b2d3e10402402a017d20127c2402c102802f23f64f948ed402fa7c2402c7b38f65040a47ec2f593c9038a015c03f80770542470c83e90a307fa00bc3bbc777104b209404253e78f3202ea9f2c69d24054f8e2fa81c4a7c305dc8f853df84f60dec17353dd89fe4f6e2a8852ea7b316dc94d53d78b6e070a9eac35724854f4e0638480a7a304c490f53cf829204629e6c04500e24f229e5c5eb03854f2630885eb277b07740ed81c52452070a9d8c5f703894eb61948240a73b17dc0e143ed80e60fb29c4c045037d4bfe03987b0890f01cc2118094890312042aa8486a1a7198c35150a784b2229a314d3b1214d018e03192fe85c3186c17092a081c721ec2c5406382ea05a4071809300c618a4038861103ba10dc7d190d3091a43641808303163a4e2459f50d381c618a430f90d2a71b1f0c0c4462982ea05dc314527986ea0e423f2c03908be435218dc2310fca0c6a87dc58b106a21f286ac4ad1096212493792e521a92316032877704a24e32314c8c501c618a403150f984f60aaa87bc61b03b523160ba88c4a1d30a0c98648c5a1d2231287ac2190ba118a60328fa3091a0f440d583f30872436487887190e3617f487c90f721f60f7430d8875277a20a431490f526ae094433c50e980c601c494050d3a1a643a421b90e6a1a7) (q (ReplayFast.packedGroup 6 0x39ba609c3f9105d104620882051e0510462b585590c2a4a6c1f98411083212146099509045a382c23184bf15e1304e4178eda931f22646e08c130ad615642418899045a020c355897506460cd41208af10216263c06b822d1712020c0c086a91d4a311471484430b46313c07a91ad0d060dcc6294ea587e6101ca018f029c53014c0c080f504b25442609c56b0ab2120c44c822d01061aac191833504820f446e08b8915e2042c06b898f07fa311435484410b46313c8d6836f06e6304c3418c529b8311844c7c2051e3d22660fb88990d56263c116897506460cd4120856b02fe15642b381812556013c2f58485040237040e0850703d63a1c7148ea508c6138c6254dc183d63a0a44cc2011131263e3488e7c91331aac305822d12ea0c8c19a824103b6263c33e8898905f118c417498fa14e020c3498323066a09042b585590906042c7d1846115e12266853860b002a05fc0c092ab0bd64bf43f58e071d5e118c417887987e6189a3f5c3310ace4d7ca9246ab92ea004c00a8323066a09042b5856106561564198856710f2263c12e8dc103ee081410088230d5639dc7a787eb1d8d208e19885671ba637ac6ed87eb8bd618449af95288d5715642b589750ac2159c43c83350656263c12e8dc103ee08141008f65090a09840158013002a0c8c120822d0d5654b43f584632a36106c76947eb8c2215842b387eb1cca3abc76985eb05a64d7c94093eb0a5d1fae1168b890bb643bc44b88990f3e208c3f583b5076254ac1f9929b1b0154b6770846315e2040435146ab8d563b842ed90ef08c60fe4626c89710460ec2355c603072e08b43158611189a397c75785eb0bb643bc23185d1112226243558774989b1844198856726b64d7c62685eb2a531744a92c1c10d7931362b083d10ace14d47328e451cf6118c2878c4c9ecb004c00a83310ace014c6e98e6f1cbe18442f4935f0ba21af49a18f6507e6109c733907d1f45370619a832b131e09742ac85610ad6159c43c897500260054191824106625494a948d85045a54b41d2950303f207d46d88d9b0c2217a49ad935f0ba2363c6e086bd26863d94213842b1b4614b46d3850f0916315aa96d5291b0a08b46bf8323066a09044ba832b131e0984a92802b0ad615642428d9f0bb643bc231889711322e243cf88230fd60ed4a95c0d7048e02ec137809d06ca0d040c987c70f7620d426f8186aa530cd4195898f04c203f40c083350656263c0778260aa4f138c1488c24aa4b36e4a9281f502ea3b1aa92cdb9008a39daa81d50300a6011c6c955039b3e0114732498f931e540ca928d932a2608140ed86111cdd5496a81898f2a2607dc0fc81db0c2236c2a90c10101d9540e4c795031ba607e40f08deb2a32375aa83c1812a0d540e2ac856b12ea011c2428323066a09044c795212a02011ca928e6508c6304c12795031cb5549602381f903c254942318ee12a323a1aa92c08d15e1548673b81f903c25482a91c0f51c39263e4ba8045131e36e40f582052a433a847a795198c22076a4c7c5590ad606040bf92ab090a25d40228323066a09044c78d8503d6375c0ed8611040a37aa4c7c181045a263c2318c132a0603d4a8f55039826158419581db0c361d7462986771891263e6cf81eb1d0e076c30882051dc125d61918335048253fc4c78323066a09040bf832b0302540ca80898b12ea098412e81ab00520e74a8c951b020223a2a8cd501073a37bc7398ee508be23a479180ff03ee36d24bad50102fe06044ba95191eba093c74e93a183564e82a8cc975030203d40bf81812a3e06ac014839d2a315406a9095011bdd540e4c78323066a09042b5817f065615640c08485073a00a40d5825d2a1e547c4ba95212a0637baa90c229045a39caa8fd51f04a20934750551f8ad615842ac85671c06093c70e550f830203d2a81cdd71b96374c126822b12e953fe0bf81812a05263ea7f8323066a09040bf8181131e08ac1168dd32a07070c0d485bd0051263e19183350482540ca7f950f0ab215ac242898f24ba262c080951aaa3b0d941c2498b82fe06044c5898d0051546ea8d846108ba377aa8dcde508c63b5aa8bc0fd24b9263e19a817f0656060412d89752a3200a44c789352a2e262aa8cc991131a24dca8bc0e11c16118c6e5550f86460cd4120950302fe0604955950f2a2b54442179513aa2607840fb8d96aa27396c0f58d92aa2354440fc81ed1cb5544673781e11d31543e1918335048206040bf839d005216fca81856b0ab20f2c241950f03f207843498e98aa1f06040bf92ab1cb654240c0817f073a00a4955832b29de38041268974aa1b03fc92e550982024972a7fc323066a0904a81817f03023a74a7f802903525422a7fc323066a0904a818e9d29fe54260f08e72aa0f03fc07655038ad605fc2ac8181035600a41ce85bd090a540c6f79507038639caa83c39d1dca08a44c6845f1e4607e43498f4aaa0715642b5839d090a540c115898d2a0e5424a85c1f91bd554262ac856b073a1214115898d2a0e377c22e86931bc9541e1ce846308c23b5c1ce86951de5540e2de839d2a0608b44c6846303863992a82c4bf130d540e0e18dd292eb05fc0c0897512e600a2a80c22b1ba553fe2de81c290b315dc1ac885883830a8c0e054fd81720622a7dc64f0cb61742a4dc3a3073e14b2a0bc4a50172) (ReplayFast.packedGroup 6 0x38d4015809d00b6117c2d6851b1da60ff41da868b0b5116b628d8e35182600ac04e83b5066a05fc1918181255608ec0c0817f255615ac2b085590ace050c34b818102fe4aac1fe85ad045239f22d6c18102fe4aac623842b03ee39aa003c3f5007212b43f2884b000e1e6c05d405b80b6146e0158c131c6a543c04e405b805615ac0bf85610ab2159c0c0805b07fa100c76992ab028707dc734405b9c6a0ed4609802b013a05fc0c0805b1bc6017c0fb8dd325564a646ef868b21aa026e2458df280bb123444c8dca80b707dc0168e35182600ac04e856b0ac215642b3805b1cd2017c100882500b9016e02d8e35182600ac04e8143030205fc9558ed31b0200b40f582011d163acc30881db03ba4d6c9f28247056e392c04d8e2e828700b402f88250285070677481c11c15050e71a805b182600ac04e83b50402050a0e0d0a71d0d050e02f818102fe4aac01681c10a36050c2d6930507ba22e474345ad89161234345856b066a158419585590ace060412e95228287017c0c0817f255600b430881db03ba4d6c12382b70d1616a43f2848b0286395c6c1809a8b5341f4774451b80be4d920e0c05f030205fc955802d1d5e07ac74181c126d50ebe24584ac838349bc3cd83b1089616a470383dd214e122c763405b805a38d41da8c13005602742f2821f0452016c3ca87930f2e49bc972884d04020174345818102fe4aaca7f804f075e12b42458eb31da638bc0e093b91e190ebe77481431d8e4ee40e08f6c80bb15ac2b085590ace39a472f805f2a264d6c9af8e4510e239ea02dce35182600ac04e83af00be017402d8e8b1c964d6c20fc2011d650ebe0168084828739dc76393e51c8102762b5817f0ab206046f58db11e3e3c0c01683fd072e017c04e8143045239bc0d492ab08fe10f47708a6514ce02c4014804f1c724dac9378779023e0eba0a1cdeb1b623c7c781809d00be0ff4016856b02fe15640c081f71cde06a4955847f087a3b846228a670052013c0db8e3919960494042881f075d02760bf818108be4dd4770402b9826107c6d89385182638d420f8f1f1b6206040bf839f1c5206ac014802b0c3a3b8420181f71cde013c71c81431ca6027415b85088287187428d8f38813b016c08680850f261ecc9f6409b80b6043404287950f261e5c937879b0f661fa41d883af0176050c13785ad0b5e137c092809d0136060c1b287e11015107e1da87b1083e1a5c7a2550faa020ed2a84c14f02f9540634b8dc49c53540471483b52a0717949f58daaaa030ed471485e503d64fac74953e98d1637ca940ce8f1d0e396c22f8229188938a66098e289c6b4a0460993251b623d9419a832b27d238d413081eb21463a629f4c4191e714a0660993251eca0cd41958f0325024fa29f7c2011d7d4fa660993251b623d947a78deb03024e1477083f9118a548470b538582fe06049bad2ab1b8138a67148db0a64b1a641da5299805a00cc6ef5281aa1209827b2c68f076900c6018802d1ba537a66d183f71b3d304e609817f030237a47b292ab250210142038ed6a503369c2008d9e9ecb08146e74de9840a37a41da4ea581722b9a71ac3350656060407a92990569304e1028c129bef17243364de98d363712609cc131b5607b46cb861d253615049424c13982636e46f48dab1b0a187c1da8da3118a36246fb869b06460cac08085a1033a05e41c84df79b4636e46cf8d850ad615646d3847f087a117c2458d48918b026424b88c49827304c1da4de982fe06049558dcf83f2364a609c68d1b89263e31a92fc931306dc11d497582fe06042e69324904717bc212847307951fae0bf818126e91e7630886268997117c57843b5876a132c3cccdb50d5705dc79e44cb876a0c8c19a824112ea004c00a84cb0c5b08147a544cb83ee39cc2f5856b066a0cac0f582011d3a3b0c30881db0fd6174431e90a7270910462f5860f27d23cf21dac97506460cd412086ab08220ed426585670ab2011c02185010ad612140228823045a18b42318c4b1c6a0c8c1988125184205d4155462d808e3b6a265c3b5082236aa225c09901750ed61918335048225d43558411104608b4015856b0ab205dc1da84831b4e1184578810b0896540c6cf84cb188a500c6d183fb1b621a446e244cb885607e46d8444b845a11845c48d7f0302176c22583f3076220843ce87e901ea54ac2a38c4a88973114a0183f51b450ed62088323066a09044ba86ab02ee35fc411822d005615ac2ac84a1131e0e941ca85db08c612144c485a12a12313c6c48589013220bc43d80bb07e61e643ce93991042368c1da8dcf0ee6132c429862d0926112a4c7c323066a09044ba86ab082205dc411802b2a06367c0d08051084a363460984252732368c1cb8dcf2a12362404c898e9b9f060403293ef1b1136f60fc86931b61304e2ee81b1045a06d4a8981f90522185c6d893431b79263e6c687d10ee604340b08d8e904736140238045008654046e981f91bd6182c4118de9086e4d0a411cdcf1ba6377c19185590662159c6fb82b30a0e549a208c4110d5622641028deb0c1637ac4ba8013002a0c8c19a8241065607ac0fb82011bae374c41181db0bd617249c24899830203d412c81eb1bad1046355897506460cd41208899131e104460982051c2e543c12c8e2983d63a62609c20518263b840298dc183ee)))) (q (q (ReplayFast.packedGroup 6 0x60e2478b08813711cc120408f813609446dc808f1b2636f46c28d9304520c8c19a823b01ae369c085848d15e5023e047809b04a236e4015807b1b1e36ac1cb8d850132035c02b81831b6217f40b68d8d021a00d41d78da7021612341fd890f26fd0ebe04d82511b7236ac1e88d850b5a0eba0c1c02b001a0cd419193cb0d16090204dc183066a035c195809b04c236ac26585ad8056003419a8323104609049ce8dbd1b25132e6c2809b066a035c195826103060f441d7cd9f0d1e1a4c6da8db11bd220ba0c1c02b011e026c0e7807b1b1e36ac1cb8d850132035c02b8da70216123456d890f165e039409c87a30ef205b401a8d8c8137035c04d8da70216017204dc4a10056023c03d8d8f1b560e5c6c280991afe015c2d0816d1b1a043401a809b0ef21e8c07284971b721a546e2409b834a069c4e48939030616240c6880510f5023e6d583d101ae00ac0b0808080bb123458440318b7a16fc014402b805600c4022805d040607e40ba8e5e80630174018802b0406023c04a843302ea3aea047c031021200aa02ec02b00ba202c047405d80ba06a40d59510811f023c7b28030811f0174018802b076a023ca86805d1e9e0cd419582611c2e094402e8f4f1bd600c401583350646541c85181db1c2e3c0c3f58497008a08ec73782291829023e7a78ee1066a05fc19585590ace060474c825d049e54440f485f1008a071475f8029258a0a847a985071c72138c4e2405da64a00c6018808f00ba0ed2018c02b006206ac40584cb0b5a026c0e0c3fb08023b4a04dc5ad099600c4047861703b6091c04d866f005606ac40581c9075e3b4c0e085fd00ca0264246938e875f06040bf803103560ebc014809b0ad61564015880b08fe117c486809314cd0ebe2d684cb076a00c401581ab1016023c34590a7013601141d7845f240e208442684ad03f238042468e668b5b00c401581ab011e185c0bf8181073e00a4048929a875f01141d744cb876a00ac047868b02ee3ce204dc08f076a026c3458dea813700c404790a71b9600ac0d5880b1bbe05fc0c0840101360114014839f1bc6123453581438126245204dc1f91ba5023e40f802b006206ac0bf8181011e3c7c04d839f0052011404ec1f91f45026e40f808f1e3e3c9c01580310356202c76b8de503023be41fb88c50b5e384a047c02b00620cd41958181011e01143f58792811f00ac018881f013a15ac2ac81ab101611fc1da8335064608ec0a1809b0c3a20941d784cb011e4a6a04dc56b0ab211fc04d8c49075e117c41243af9dc207e4732409b81360ebc22f84cb011e31141fa84011e050ebe769848b1dd1050e0bf81810052262c2de85cb0cda264435384a50ed6267204ec21f028602742d64143808a53fa04ec1ab1016050c04e84011bd608a4737409d835615842b383af013a187441282291cde080c72f82d326be4a1494d84210a5d0ebe4058143075e2096a858dd2875f08a422f8e6f1cee431c1d7481f805600c419a832b030218443c9c1db04c216be07e80ee8b5b37942d4c2291f45050e2d68dde800f117c00340318062497401880fd005502762b585610ab2159c6f182291cd100c604e83b50b5e050c195833504b600c4191809d047600ac2d485c712e608a405c8e67137a4e7c97145a980620274015880b0f260fcca88856b0ac215642b387b10b51202e0bf8181073a011c014479382860cd40188323013a08ec015856b0ac215642b3847f2a221e4c21185a98b523a2a3c9d5110ad615842ac85670f624a042d4c1e11cd1050e04e81428063027401881439bae07846e9403186560cd40a1825b0ad616a4191809d047600c401583b50ab21e4c40f847f1016117c41288990452311404784ca9133396c9d38e010c12123404c824d271d20960bf81810052262c4128a7a903f0cac19a825b0f2605fc0c08047005216bc40f482584521234700481faa2a26ea3c9c17f03020fd4405804700521e4c345951f12e6270411488b2901739947058e87045212341268c148fd30fd477047e1969602e4577479386460cc41f983fb28fe39bc79c84f109e608a47a98e3905660a444bc45a9828616a22d6c2291cc916a619a809d076a15ac2ac839d08fe00c4195825b0b5216b42d7d51f0d16544204ec03100560ed42b5833502fe0cac2ac818103524aac022847f005202740a1825b0b5216b4a8f868b0b5e3a647018e8707f6123403287e48b5f09340f68e168b5b26fc4e1845f091a382a2d4cdd71b96146e246824d1385050ea8b802a813b0e7c0158de31da6117c48680fd073e3a2c19a832b04b6383c12689be80b706a4022802880633a3c015817f0ab2159c0c0803100b607b40f081e91e3e3e8c75b81a9255601149f292c500523b5c7188f2d0a0e138c4e2824d01fa384a02ec68d1e65016e19a832b01fa096a018d25d1d1e3794015833502fe0c8c195818104b6384c12688ef11d600a4022823b1f4608a4573402b9c6a304c015809d00620ed434b8f328063146c018805b182638d4015809d076a16a40a185ad08be378c02e809a8b5b3b4c245868b1dd1050e28d80310b5238d4609802b013a0ed42b5817f0ac215642b3818125561a2c0a1848b03ee39da04dc09b1bc500c60bf818100624aac94c45a98a3600ac2d48de307fa38d41da8c13013a16b430193e88b5b017c7b345a99826) (q (ReplayFast.packedGroup 6 0xc5416548a3883a022243cc5f1046a070a3d2c0710c364ff23d1cf8b03c23e221dac17f03020ed23cdc00d25351e5e03a80f48c5b3bf476d83f51e3116be0ae852e8383070477c83f71dad112e33180cc8823007498343b58352012c01443af8e0e14d2047c05b005b0ebc04785af08221fa4015807f075e023c20887e90056107c2d7807700f60cd42b0832b0ace08147818e531c2e112c01689bd04c23d3c29a8f5704a20ed2225cf03092e12347a7868f1e3d10461028dc0811f0ebc208808f1b621fa46e7402d8c6a0ebc19885670b5e185c20f92b7040a07dc7818e171ca639bc1cb805f0be21fa40158deb003a0034016809925fa07140e182a10546087c71c86bd021a4e4412380e50f461e943cd877910521e5c22585b30c5a021422a8ee107e64a8a20fc20527dd0ebe34589c10fd2104404788a3075e080476343af882227043f4808f114600ac1d7807f083e22cc43c8077118a125c45c48798c1a179443c48c58402381a45cc603082227043f4808f114622e4016802b00ae3d9a45cc2011bb5228e459860d118a17944e087e9005600340e280570822023c2b0832b0ace1a2c9688697137a228c34c818307e61d6c182870f07ca14b445c900b03d6375c7478e8b0fca3a1a459c8b3118b10444e087e9011e00ac03d815f075d22ce34b89c108221fa404788c50c2222ca1d7c1eb075d23164e087e9005600349e585e5038a0074208808f06560cc44e282e7118a0cd4195807703b21a2c13049c583521794198856705461af4a4847e980961fa24e0c4112a0207dc34b8e7c937b0cd4195939128de4d7a355c6ab1e3d1fa62f88237038510460bb87e902ea3aec4e08071137a01c40c0802b08224c3a4e0c1e91d2526f6081802a8fd30034020802a8f33094c24b93af17411e4e2718c988d571fa4781403182fe060401844118cc6032a1dac50f1935016e1da805b1e461e4c7a584311e790ed63cc82051e96104477283b5001a016c79193f1066a0c8c12081f7279639ca208c3b500ae003420886ab00e236d410281f704023d2c7398ec30bd627040e246ab9d3a1aac4e244118d5636d420283f91e963c1c79e89bd076a007400684111d3a079473949bb95d202e458d43b5876a3d2c3c9c2050f31146e19a832303020334068804b04790ed61da805b1e46146c94f8f07020e497470d84970d263d72316c3f907b9146e02d8f230a3636d494f8f0700564fc477283f9020e2d3228dc3b501130414020809480b7128428d87931bde016c19a8323047a040c044451b9b6a016c0fb8e72882305fc0c081ab00fe00a2044c56b0ab2060406880cb009a11f202dc7931bde12842b5817f0ab20604025805b1d3a0224955847d261e104407b89c488231e4c6f78181009605fc04481a900520e7c783805b1d3a0cd41958e1b04b6146a044c08913923952044c9bb1e0e104402d8e9d066a0cac09b862d1c36123412d808925f118b6036862c9393016c74e806f1389022619a832b01ae1234126808104b6022464549bb80e618b66da805b137510463168db507fa101c78384111e9526f62f593ea8c5b18b41f987931bde012c191833100e63c1c1fd83f51e963b9479e85eb21ae4d4c0e2877782f60aba316c7931bde012c0d4817f03024aac4de802880b705fc0c0862d0eee36d4038805b255626f61cf8ee507ea3c1a3bbc62d02fe06041fe84031e0e3b9403f92aa8c5b26f403b807100fe18b4308877728023cf23bbce1b1b6a3c1c77280330eee3d743488f68938300cc9f282a31c7a3d849b293b88c5b18b46da49bd8f2637bc02581a902fe0604014839f1e0e26f470d848d14d606040bf81a90f2637bc02580290ad60e7c2508f071c3612342ac92ab08fa4c3c0818db504023b0c9af802f13824d6c21e49c1873e3c1c2b085670a6a39542878a92937b1e4c6f78181009612842ac856b02fe4aac23e80f9261d1e4e05787931c3627044de89c583d636d24e0ce9d00ee00aa4dec7931c3602bc03683b480b705fc0c0805a8f2702bc3c98db5137a12347838073076926f64de8e9d01ae12842b58559015e120c19a83230656090412d824d192602e460a49bd8f2636d4057807107691e4e06b84a10ad615640578483066a0c8c04189bb00560904085807f0f263c1a4ddc1eb1d39262e1508502921f152429f83e88f2712343c94183830600ac03b806d121e023a49cc34f0e71243e2d788c58d2e22ca45cc1eb1d1e122c74548b383d63aaa451c1eb1d41226696b8825a4320e120c1c1830d3222640ce85a102ea2094047489983061a64084808f02f220961028f38903f01fc851480ba6be14ba3c9caf301722d5a0c1c7930ac218fc1778335065600ac130818300e24e44085875d1016207c5818acf04da0d041b28ae70cc253dc588481f8ad615842ac856704d62b545a480e10cee3872405cb090fd709ac59f4183866a1e4c195826102ea023c08581eb2a3e380c75081831d1d1e4e3c981790d1a1a3c2b085590b4e0674015808702151e4e015868b00da01dc04785af83d6081474c44cb86160e421d7c2011d05023e015800d066a0c8c0478d8900ee132c1d79501099700ac0478d8900ee16bc6cb408f8056023c6d1807f1b2e132c2d7c1ed1b61132e0478da32a06132a2d6c8a3024d132e015808f1b4601fc19a800d06460ebe12093cb2a25) (ReplayFast.packedGroup 6 0x15dc3a3554f86e6324aaa6c3730325552e1e18133250d55262ba84850ac6141aaa3d52d008a0aaa01fc3f3007d55161f18440aa8717ac2f382b0aa830d9c1c287c1283d54fe0e4953d8cde035c12f45398a721344a9dc3b7250d06f60de82b0aa73186c3885537a0161d3aa31d4630f8d54d60d681ab04b954ce10b80eeaa6348543a65443a95e0dcca21552f84c2097403b930aa9df03bca77552d855654440e15333a66608c2a95c06d26154bd639992f4aa53134429c8575076e13fa9f7d21327de1ca41b592172426064c16080d7100a08241305527aa4601ec12d42c186da35fc1608190aa4b4e9c5524e418e623902a91c26104b6185c0ee52a98aea4aa2a90c6c10ee9547e96b8d30aa371ad492a86dc90d721ac288551789b215b2a8ac2af2a221ade35b86dc950f2a1c5458028aa274874a144f6986e6485c9098f68aa230aac2fa82aeaa1f0ab42f88e7aaa1b23343a8550b8af2197c3a35507a42635fa996c04d2659540e91293a8aa0315d423e54ff8c321c32a7ec6f5098e050428a54d98c361c32a58c78d119952763d48126a92309ec6e7530786f24c1a327c67b0c9d522e2a88500a8df15942ab85009bbf19846ef5457a4660e12a29c6f5098e3052a27c06d00e2096aa1dc14b293150c6197829f04795086a188390a82f0ddc3b68390a6ff0d5c0db937ea8030d5c36b86670e814ff6100820503d644427d8c1e91f614fbe33794aea7db1bc4a22477b869e061a107c20f0ef536c680381f91f59366e3788d08883f107c6d882031b354fae2b385610a594fa61fb8fdea5f70dcc97d53c59f7e07b48034f4b869e3d2a9dcc27b05c54e1605793849e9f0d3c7a7444b889608ea9dacd9d040636ca9d7c6dd05594b263799444a0f74b247df4f8f9f1e41ec1039068a74f0d3c0c387c32915136e26d856ca6770dcc6e0814126754e761b89460a7230a7419d538f823605f29c2c78d1b793c9e1a78f26a6ff010411d52fb8422096c92b80d70cde4bec0c9537986ee4c1a9bace6926d7184412e5353837226f299cd47329721d5a997c07121ed4c96130825b0c2e4c3e03881dca60f1d9c1c852fba42a52ba8fac37f23e94be62308738a59b52e493f81d700f614c2964cfad03ce401a95fc3430e6d4af6383875ca53308441ac86610e8e0a8c11e52958dd235fa327c64f220d4a0609882b0a49b1a1c95d51f58d0e1a1473751c38cc608fa8b4c811242e4b5c6b650f5a4624b1a863c65f2591428e0268500a0fb1884391500b9c1e233a7c5d2910a613e2628485309edb05341f285309ed335fc85581909ecf154c2b184849ecb06bc73b4f6184220dfc34184771cd2186c92b4f1f86ce3c7a7aed4af252a064a7abd21d28ad3d4e23191409e9f1ce49298dbc9e9748743dd8dbd0e7202bc31f93d49e7b1544a414f2d864e0aaa793d21d0f760d5c6658dbd0e720cbca1d4f238e66085419d4f1f916a2304786cc931c1d3c1e03680949e07130c3524ef9a43a1ce2774c17f04fa489a770c34f1dc2061a772c1b7025a0ac2770d25327513b4e25990d29d8f332c3e34ec380f6076a75fc6dd055d3ade2ba8e289d670edc2404eaf8562367c2824eaba432064a750c36306ca2e9a74ec357065e0a7411d4e99815e36f2749c2f917953a3e1978321066a3992745c32f06420ab2743c12900513a0e13f86bc9cfb09fc73dc2ad055e013c0e14999933226742e84e7784fa00a2739d3c5087939be1ab9227248a09fc2e84e6b8aea0edc6f284fe9c271c147094e6984ba392c1304e67809a110a732d24521ea0cea72fc36506c22f2a722c3631c89395e90e88c49cab01e421f4e5380ee4d7a725c07703b939161b08c729c8309fc19d41958282065271ec5bb0b6e1c42121c243056538e619d9245042a174214dc357053538d60dc823e9c6301341e746b98d721742717c443087201cc9424e29876e11f270ec1b7047d386e1db8dee853708f414d833a9c2f1a1c2e84e138dfe1742707c8190709382e9d48e0782361afc2824e0386ca064a700c685220d37ce10a863c9bdf151c2824deb828206426f4c3b70a8e378a6f2c56308f9378e098850484870cbc1214ddf842208f26edc67d0d0217423f2c3f50fc9375e39492be9b1f15e46c74dd38696505a355c345293907060e086aa9b9f0df4a584dcb8af25362395c3fd20f91ace39586b2900f0e6c4034809873620223f9c39b0fe520ce1cd8832899f0e6c2674279834e09e23bec1a70ef91fb60d387ec841f069410747f187321fc26e2c34b29f937061b694209b7b0d3c0c448a380e6228a01fc03f2385147601e93b885c314741704db98bd607126dac39f267121c603488709b4f125c301825126f1368e8fa87150e3245a26cfc0532739365e21793b4913b01fc44e4d9380a64cba6c7c72d08e611b497d92709b1b0dcc90b92131afe064437481370a5d36261c2923329f9361695193730475360e45a92172426064c6c0c251295d35fe1b9874c99970d3c3dd921d030e514c9d44c9b8afe0df43ac4c998ae212dc2d34c93a42e484c0c882bf0e99311e3b392ce982b4b340c845ad813200d42d64c1386da493253dc58b14cb4af43a649c9888e153a4e2c7690b19270612e82610142513a4dec35728660ab2462c343285122e63318240916719ac964447786fe1a0c3ab42cd88de11dc2b642cb859a))) (q (ReplayFast.packedGroup 6 0x9ec73456af869e3102a19c0cd036e50ccaae569d89aa0552986c27f26195a2eb57968b2d395abe5aa94df16555ab620291889b130d2c6c456ab8cc25542b20c0c92c8212029dad3b5040208147604ee586ae06dc772943105555aa605796a786820622b50d6a1232a0fe48db56a5835a08f2b51c3f71fc15a861ff840523015a7e9fa8480ad3b2d842548b54ad3704dc298533f8be64cfa9e7c4d9279d5a663c68dc4ad2f0dcc8d656958c221a8ab49c14f27715a4695183c7258617cc158568fad1e08041018ff4ad1f3f1c1029162ad1b5954351568b8952537c59656898bce17ac1565639ac722cf2b43c1370a595a162f483ccad0742bc8b582c3221d5a0657e8b1304d22d22b20c0532c8150c61ab9430acff0e3c3b8567d86b253843a353fd89b654527dcd3fd1f7207b41018fae9f734ff47dc81e91f9159ee2bc847c89b709f426d4df78b7637da26dc33304fe136ab3cd6791f6e07847d2567983ee07ac864567786825472b3ac1372c9559ce5668dc515b159c6475826911c959be5e9966d9b8a2e12062c0c5005159ae13d837d05c559a62f89406a79f09f49e75667a316063ab1acb011bd62c32150c2a12c695996566826d15a94c36369930cacc70c9c98656619676597e1358b049c730d5c71c565d90ba1392b2dc4d70dfa14ba7a9cf5322b559663dd8dc4acaf46ac8e583ff1fd150d61ab9434acab17bc1e34e318bde38c2a8ac16d02f25452b29c327063a0aca743c0431d0d587e181961e80ab04b402a56518a3600aab27c0732c9b011404a528da51a0642b25d18b03213aae1b28eaaac9302e456c5647808a3c1ab22d6452c8e079c0ff8fb6ac8f3e940f990c8ac8b43c47fa81e52255590e2f986dcac830d5c0268051048558a6b148ad4ac7f0cbc19082b2937b0d5c0dc85e7047a26f4197816b056558f613e8129023158ee03a8077277158e6583826915e158de0bc8500ac2737ac594560fac26583ab1ad2a30546141273bd2451cee0ceab19c621081d583eb078b02a25f0944126912eac63170c2db86dca75f06a40d793aeac5f01d4036817cac5b1884392562b959e09ac56a53af8b9e16fc9d75235918a0d0c91a5629959a09a4567562786ca58962c6928d0325588e4128192ac430dbc8d6561f85f62f02b0ec957126e21844b5561b85f22e0aa28c36928a15866135826d16fd585e1b291acac2b0abc35a8ebfaa223afab09c26b04da2b9ab08c33f06862beaa06c649069a5032388c5cd0b8a1c42b07c26715d93d76909921704220dec7ae560d8032003409a560b8b9a16f4371560986ce0d94604560780f614b2b02cd9f294e580e3738480ac03131429a559b8ab2566c04755ff8aee4b543a155fda82645eaae6c34f0f7648746de8739015e5732ae9c6c92ba5577613995dcabd717d436f55cfabd6573c67055eb8d8e57aa053c0a726d956c6ad88ce0abf7003c00680eeabf3071400c85bb05091ae691886b90ad91c4e3898758abef504ca53873eabeb0c241c855f38d760a12164c36b059157c62bb9270a8370d1ca0d531982824c62af7c15f269d1f6e3ed81ccabdb0d1ca3d558986f65622af5c6c519b957a6a0994a70e81579e13995d2852f0cf414b55e586861ce2af1c4d70ad922de30c88b6abc31ba4390553f8ea25534a9f82c6abbf0dac1b98d0eabbb082c1a287eeabb7170c973559f81ae567a459c35b116553d613983612ae653d416354ef8042006ca7755d986b60ceaaebc1c5047d55deabb8186aba70d1cae955d58be649b2ae9d5672ae957469948502ab9f1b246b955cd8c7e08faae5c707269d57269288812ab8f1984ab28740ab0f0ddc1a99586ab8b32d4ae1c3412ae657063799558ab7f56fc66282f9196956fe17f82f519e156f61398294ab770dec92b553786ce54daadcd21724263d72adbc33d2b5156d626885750a76140aad9c7bb2ae956c61788d0cab5f55d492986cc9c1f0d3c46388cf28ee383aab3c1252acd56b602080ccab570a0417355a986ce569e17f8384ab4b197c39f55a39022484ca30547b8de651ea40dc1370dd2206aad0c2271009372e1ce83a12aaa372aacfc1370dd219bc923547b86da0bd41398d7f288a4c6c46480d70412200ca3d825aab3b1ad4386559b8c7e52d295ec37d257956661b9921724260644a308d7f0de60512acbc60f0ba1561635f9584ab2b1ad4a6e870cab274b5c62c5477869e51daac8c6e928f54c661b686fb263237023c1c11d02421e0aac7c1cf04b55636140833aab17012c6dc5589a42e484c7b4832f1eb9561e1089251118e1f1c7ae558583620a52ac1d23924965182ac0c5eb047d55fe31f84809d6712cc759557daa76158c96e557b8f86230491c5249a4921f1aabcc6e9269d392e3088e4aaaef0a449d45575868e04940c3557386c20e12928c34f0f7648749284f5d86e63d726f5c36b1bd555c62db86dea4a336f49288738a86f50dca0f556f8f76061aab6c05327610a4e3de87f9052551de3dd921d030e0a3c9d442c982820b24a3b8190aad7179c36f556986ee0e42ab3d25f052d5596120823d2ac7012c9f1555f915a557cab0c1f903ee3f22aafc1f51159557602580490555366eaad8d9b1a1d556e37986f51af55566a8388109c2f1a1470b5557855e013c1565555804600540654c9386da324c3dc555386e60642aa8c3590db2) (q (ReplayFast.packedGroup 6 0x16f40e283f3012a0e742e2810907e60c9419985b52e6617fc9a18f051dc60fd4790482387e6011404a83370ad20c9419997372e925dcc41197712ad95dce02283f307d615a419b80952e6e5d240bb85b4ae93022407f80acae6f01141f98095066615940d480292e6e0424411c3f3008a02541f58337064a5d242dacedf1e020fd478e43eb87e6208c2da804500e6593c1cf83370ad206a41f588a301fe02b4014975b22164c4abadc337064a06fc0e285f104815cde0b2817102310fae1f983eb104616d4bad977302ee5cdabb9c3f3104616d4b278337064a5d22bb8d3490bfd5d6eb279769066e0c9477197499b3e5124951482387d65da44118ee327ff5da40d485f72d8a5daa411c3eb080e4ffc6cf97252eb61c6438a97492eaa3cbc4118f40aeb7157c1cf81a90aae1ccc2b483390bee22dc6cf8f4310463cc29ffc7310e5e3b7c7b7975b1de13dbe38c87151d625d547774d919ee21c547b747d99dce1a6c77b45b583520fac6d085f70abe0e7c2ab87330ad20ce445b8dc32ed236cc1f993f51b5e13c438a8dbe87d70e7c39983370ad21cc419c855f065a155c397833303520e541f585d7080a16d4b6288b70ba217ec30a93ff00ae01f403c807307ce364417682651b1636646e18dbb0586094c0d18c7118da31dc0e686710dee1f629ffc3eb080a06a42da96c507e610049ff976f83da36629ffc1a9073e5b1419b856906661594022964f03861f7c0b28171023200a4a4280ad01fe07b474847df83da3a5a2ffc1710eed16d61f5840507e617d42f885b70bae0e5415a93d900ae01f403f80731b2236646d78db71b7e362c2ff93ff1b7618ac12985b52eba370a2dac1a30d5a0b0c2da87df03995db61cf83370ad20c940d488a3015a0904014910b037d0faebb483eb2e5a36ca743c3370ad20ccc2b280ff020a02b40148e870232059479d5769835217acacb43eb88060fcc7908f3b07d65da4284976b83d63a6abb4d75d065a0ccc94882ecaecf1a5478b5505aa0a23a2bb2d2fd0d455b163998731073e5b12bb1c6951b915d8630b87330e5e123434482591b155b469fa84f32da15d7e398872f0c361c2abaec7310e5e5d6aa7fc7310e5e53fabadc6190a321c2abacc7151e615d5e78787151e21208e0298337064a208abaac7310e5a0a8caf55753871e4c829ffc733066e0cb439786152806096c3444823a7fe208c1204cb19962339c17a8cbaaea3169478e574f88063becba6c69d1e2d5d2e34e8dc8ab2f1ccc398839f2b2d5d0e2fb87310e5a5d0aba4c72d0e2a5ca476584f12c615d1eb6893f4ae8b118c1d8574389e21b72ba0c3ff080a3b52b9fcf3b07fe36bab9ec337065a09743978e8d1e160af41278c710de231dab9dcf172e733bdc1fc8dc8943b28bc3788a1cae6f3b7c2008f1cae6b14b43875733ae660fec2008ed4ae673bec1fb8ed8ae475c8c75e57319e020fdc76f572f8bea1b72b96c1771e755cae75a806b1d095ca638c8ebcae4f184c34457258e661cc40d4839d0bee1742b91c7191e855c867828ee307f236cab8fd3f5096247eab8ec4c1096e034434a85a120a15c6e1159020ac9b01c4b2657198be6487a000c3f508ba176c1ee8001076122c62ba88b10a0d54361b892d70cee1f34a8656ff86ce5bfab8bc4b90cc61a928fac72f23e95c5642b858aae270be4ab945e1807617840da55638546558ab88d711237d5c3e198832b05c54296b8791be85170a2c14690a4ae233ff41fc919eae1f467c1fa91d4817708b405d53038c124c0a626c4630072313487747d58faa0732805d00b29195c36b5c948c8f4f0c7418f87a7113a0b8ab85c56f09fd5c262b1855509fd5c1e2be9454a227156c2d350cda19a3ea47e581e31f75433688981fb03de4332889d0dd03ca444ab82c10309015c0e2ba84fea8430d4ca10521f8ade14dc90f45878b0e499c9d4557f90fa1eec90e8dbd127202bcabf57018ef64d740c856ff8686162c53d887d110e487440c96fda57e5bee38b8384adf309ec1839138915722ac95f5107867a441ab7bc65f0ebe1cfab7ac3550eda431ab79c6f123a55bc61bf8756addf183c1f451078b1e1da4ad446538ca6441ab76c6650daa1d1ab75c37328c15ba619e95a6adcf038424e56e5868e061ab71c37114f55abe1a096ae832b0dac0ca4e0184323802a1cc371287154d619a808f0c7e0c8c12049c1aa6a270298dc36d26354c5e1799316a1ab0fd486a53cf86824f3a893c1f903c2449a9a9c5e726a5360e1b18d82a8db51b42c556e19faa10047fa46b78af61adab6fc2ad268a0aaa897d12f20c6093c83b56dd869a1cdab6dc34b03115b6613d816d02c20abcb6bc31d05cd5abe1a596aeadab005c00680d2a8af310ca6f8c2ca79f515c0c4510b82524f3a7d8cfb1221607ac7e04fb184023ec2b69c4130a9554062799500ada313c415756cfa4a62182b66c7bb1b7a02bc1ab82412d970cbc6655211999636f41979210ac6b58d456756c9847e06e431356c7802e0034065528da51a1632b62c61d0ba138c61b98dd688f711ec71856c3a51e14aa10dc21b0c793f0e7e083f71f855b0610282012d7f45141fc914ead7b5a84b51cfd52d463fd21f7c5b707dd5aee1a58186ad73512c4664a6594ca1632a36d46d10f55ade193831d05595a960d496a4ad6b239413388eaad670d9c6eb56b1865e) (ReplayFast.packedGroup 6 0x141c1708df909c62a421edc05709161fa40828ea90e661cb42f8866d043e0f741ed845f040608140f68ddd1b0e3764962861b1bf21c546fd43db8916041475485f107a20fac6a48439087a01141ed81c487bb001c6f643db8ad20ce4192855f0aae1cb419985472a290f660828ea900ae1a8c154c48b0c060fac39987310e5e06a42f583db0ba2104454e8a7d08ba117c33983dd03b6091c15483d90a161bc4baf802e8553117400a81c507d61cc43968827105249bc9ab86790b5620b47b182a90dba4f1c170482d8e5a2a641f5851d0d8a0b840988a9087bb0cdc1968e9f04ba093c4e143db891618442f583eb0e660cdc398832d0352188c303845d08be19cc74f825d049e322a02bce371dc6015c77386971ded015e0828ed91ba23bac2458dd11dd6180c08283db1c6e3b8c2f58ed91d520fac39987310352181c6d38461113e378441680a107ba015c02f8da101ee03ba6e8c3db214e3a240f581e91c91369e71b8ee30bd6041475483eb0e661cc40d486071b4e17ec30586111dd63a2431593609b4f1ccc398872d0ba2104454c86411dee1a4477586030cf2091c12795191d11181e6a48a7d1ba10f6e71b8ee3020a3b641f58e0d091a0f6c6d3882887b70194398872f07ba0f6c2fd86070a161c2c7784da7a6ae369c77586911ded38de101820503da3ac46d08e8900e24d7c71b4ecb812a39360bd84389c933ac40ba8da09c7f019424692369c6f3dbc7784dd18c4617423efc0392e891e6634b8f368ce71fa434b8dfc85c3117422f8e3f0fd237420b9c2051b6d04160b982e10ce6041438d8ebc820b0b8433987df02e61e6438d81051d611f7e33982e102e61c6c76847d9a4d61622339c79902e610ce2198f3a85c305cc7bb879907d61cc4196872d0e5e0ccc1708ee31e763b047aa8f590bea0aa471d86dd007a13743ec8f4d0bb60ecc40e92e50ce63a6c0f793031b66142c71b46738e5a17d439886728fb31a6c7ad42e185c2175c2ea87d885c30b847a085df8bea3932170c1730bbe0aa42fa85fd02e63ddc1f587310e5a1f7c7668eb11c5a00f436e84dd076620749728ecb05c25d7c724850b00d20f7a765c5fd07a20fac196872f06665cac74283df03e6142c6ce8e378e1e059417147df840e07c43ef81771b311f7e2fa87310e5a05dc6e186738dba14ecbaf45df84063b2a0b9cf770f321f7cbaa81731eaa3dd4ac58ea703e605ec6df41738fbe3ddc0b9946f1ef105ce3ef97550f320fac71b80f302e638ea079cee30bbe562c74d806b0c12068c1cb85570e5a1cbc2b2811b09c61474283881d01e64b949f09303260a184c2858f510e1e0adc0e686770ce654846bb4e37ab1638dc102817b1b31562e398872f0c360b543864e379c6e51be2cf97529c6f07240bd8e36a7c31cc4397870b0e1a142c16a93031d351f7e7bb87991e863ceca3793970fbd3dde9f081790f323cec9f08f7728df08146d753e18f324f84b948f3aa7c31e64219c177276904162eb83eb0d361a5476293b51d9231340f684331bba3a14082964c9eef4b1438a8f409c6f37240f98eac9173013c9f048719eb61c547bb4799917210c43cc85eb07d651bc7268edf1e8221c471b93e50e2e3af2438c51d103a4b944388e5103d6080474b935b1d7951be45c84310aca1e641e887310abe1cbca37888d03d63a5aa37c69d1ef1476ea90881c9c9b1cc439682a928de1b7245cc7990d3a476c308882383d63ab23ccc6992e9617ac1e88733066e1cc42af832d0aca011421a94090d2617fcb23809500de593413284110c1a1e622ffc337064a39321f5c3f30bfe208c45c92a307d631c434e973898e331c41fe83f91db131c66d483f51b410fae2ff83f311724a8c1f588231b4a5d3c76a48b9904617fc1f583f311724fd46388ea98ad2155c23f87e908f922e645c8823009e04c46dc48b9904617ac1f983250aae1cb439783330aca189c30588b90fd2562c75493f10d4a5c8428182af0b4659fab90c82307e617ac313860b0c1a18442ff83eb0abe0cb41998565054613c4172852b2e423c44b9e8eb4ae4336bc1fe8f1c9d53208c45c87e90bfe0fac2b4855708fa31c634e973a917315a42ab88b91b3e11fc34c848491730cdc19288b89047208c2ff83eb07e60c9419997211e0a55b49fa973f09e213cc4c548238bfe0fac1f983250666208cab693f502623aa41ff8c711e013aa60988823064a0ccc6d78c7189e2262e0bc82ae90475d046d283f71b4117fe1f580450bfe208c6dc956d13163c1463897309c9b04141204c7180e23a340bd81f11d69262e411956d008a36e42ff807107d6262c77181772e61262e1fb973290470cb42ff806d00de01c400e83eb0e660cdc39883330352021c4118e111d1a39344c58f050bd6174412d860d049a0bb478882c31601262e2ff83eb00e23a340f88eb502f6262a411c5ff00e2208c1fb8ea905de07c419283331d2e3a240b88c709d530c94199898b02f605c47588c71a6920aba4c5c3eb07e6155c2b297311d7a4fd4962898a904717fc196806d0abe01bc03883eb066e159412d88232e66183430587998a6a05d4196833305da1e6472381e91c911e663cc8e0503d238223ccc7991d0a3aa4751850f057e094463847998f3207a4764573382ea3a6c0f48ec0904717fc00e87330e6206a42e885eb2e5917fe02283eb1046))))) (q (q (q (ReplayFast.packedGroup 6 0x185435141058002367c19b832504825c941f581050c16184431192a3018e2d340b2848b02e307ac746416583d63a8a082c2051e75015e19b8325048100ce45c85028007000401980032ada15a419c83250abe155c3968057076e4ff202bc0010066151c8fd4033864a00049fa84f12ada0ccc2b4863f09424a8ca80898a800700042a0853b27e90006000803300fe1874bb480570106000c250929125824a12019c05700025da4102976a800300040198f05040a015a019c05700023b54019800307d6041478485db08ba0ec4410889502ca087c9bd81711e1505960008ed500060414784845d00ae00cc1f585db076220742f583950e661cc40d48fb3279600542e8861102e63a3478781ef05463ad202bc00309423aa400083eb0e660cdc39883250352015c2f597691daa3694a0481051e12090422e81711e16181c170816482e31a4478b410580025da434b8f1680af000402b81051b4905962478e10820b0004782810504063ad2082c00102f63c02079c1ed1d19015e0d4805701e604146db85f12d8a5dba082c1770bbe0e7c39985690672157c2ab81a91e7e3d042f88715116e3d0a079c057073e000c2508ea907d61ccc19b8731065a06a47a68ee31b661fa42f88ded2d8a174422f8e9b0c2a3d4412e824f1912024c583405780ae5cb407981771dbd03ce196833301e6142408282eb02ca05ec173410581e601cc30e9285020a080c75e41058abe1594169880a81e7000c22e863f073e128475483eb0e661cc40d486a30c2a17442fa81ed1d2e3a9c2ab8565084205c4715850714d1015e02b839f0e661cc40d48db31b7618542e885f51b7e017e38a8dc32eba36ba02bc63f0cde000c003c4a10d45000e000800300be18fc02b80f3020a3c140038db2820b5da46d2843528121a4c2ff806580ca3c2a079c0570006000407981051e0905ce2fd860b0c1a18447858f111d1a18ac35681a30ee90416000974c81e7000c02b976901064ed40f580f31d35015e02b8003040a000408280072ec636ea082d7671e150196022866f07d60cdc196964d1e0e3a34708826504a62c1202bc00300be18fc0328057008a01cc20e964f01fe17fcbb683ef0385015e02b82051b4103ce2af85650c3a142403f82d305aa4a6c94284190a5d015e001806500be17541f58c4d01ca08146c395631b7e015c38a958b1b85039630f93b480cb000410181ed040a3ad47468da5272e4b14bab405f8002017c784869b1e2d017e0d4839f2ed2017c7a685f12d8a3a6c0f58db3008a01cc20e964f1d0e071202fc1a900ae5b142f89291083a05ca02bc1ed040a3664003c41d0212593a001c0011df65da4790800300023becbb48f21073e1ccc2b483390abe155c0d485f5116e5d5479887191d71000e79787151e625d7478e4001800204140018f21000e3cbc102820303da36a475c8e91272e5d62003c205040636a49628eb88007041400087990bd6000402b810507d61ccc19b8731065a155c2b281a91e4a000c79586030c56001c2e8860d0c223cc4748805f1bce097412781eb03d236a475c82e1258a4f9470a8f2f1c66141c24b879280bf068c2ed83970fbe207497287750dda4c0a003c015279600040828f2500063cac315860300ae176c1cb83eb066e0c942ab872d0aca09040038eb927ca558c71985071e5e138c28e8aab11b2476a003c01d066e0cb410081e91b523a4417082612a31000e00081050d223cda000c05707d6001c001868b0d22017c22e80011c4a429c4118ead1b9207a40ba8ed080bf1a447b5400380ae000c22e845f00be3d343f48dec80bf001c02b800308be017c3f4868d1bf9017e02b800308ba05cc10181ed1d8a3a7c9cb92c5005e1c547b14003800e041475483eb00be000c3f48ded01e60f646e6400380be001c02b810507a20fac1ed8f4d1bda000470c90a71d3607ac0f48db31d8203dc72696468003176c032848d095a435442588490006224c93792e50f42000407285b104ce192a1edc00700be0fac1ec83db091a4bcc71f43db855208141018d8b1c124e5c9628e230e2a38821ecc10507a2429c1ec804b03da08141018d991d0a01b407b8eca87b307b46ec40f387a20f6a02fc05f00ae0f640578007020a3aa41f586a901e60814903820303da208442684ad095e161499083dd214e185cbb08e09261e0114182975a87bb0e3c74240f3815e0cdc19282410e621cbc7a68e190bb61f7c11690a7103a314c74d92e52606142c37888731eb1017e003868d020a3aa42f8800700be3ab40f58ead03da36cc1f581ed03d23b0496288b91eaa21c471d80f31eb10f66032848d0fc90aa670c81ed1c09017e39890a7131e29f42468e24800f015c0828ea90e661cb40d482a900be3d7c3f485f10cda37d410f845f000e123470f83d91b760f747a8820303da3b2475192c5272e36421eec6971ee50f661e887310abe1594102820103d63d447648ea326b6184472985351cb2524c7b8850f1505017e154805707d6176c22e83d91b76017c019936507610f6602b845d0c7e0aa40828ea907b21a8a1edc48d1ce635221ecc3eb0e660cdc3988325035217aca048607091a387c12082e180da03dc98542a9820a3aa402b83d10552122c1f587330e62155c396856503520f643f485f10cda087c1ee83db292629ac53e843d08be080c6ee88b9258a) (q (ReplayFast.packedGroup 6 0x48749d4871b02f24522256c39d233d05c625685a50b3605c2256c39d23263b6476b847285a70b4c0b38429873e0e7449384bf05850b4e154816705a610a425f89268853059c15482d30a8e1cd42de85cd073a2a9436e86c5231d0b4e1ce82d30b46464a154c167095a165c1a785ab0852128415495130a3910a621385ab085214742d88549154916c62a384288a3b10a42a087350b7a173426e86dd115221f4214839d0d8a46a47778eed0b4614722d5c5ab084e404a2d5d013085212841ce87bb243a36f449c80af0c7e1204a1385b0895b059c2148419094216ac25682a90b1621f490e8939073a1eec6de80af0c7e12042d8c54714fd12b621484a10a8612b453f42a9954a2a2c2ba82a88b5710640b383dd10fa22a426e87350b7a173436e8597085212841a7839d285222fc3c68dbd015e16ac15492e30aae150428ed3a702361b14ad784a1073e007400a839d0b1614744fd8ab3087a187c392871d05de1ba437886f505622b1c51193c906fa4aba2d5c027003a0054011858b150d165e2a4842989420e7c1ce843b0852024c2cb45a986ce0e122cfc303279d165e2e687350b7a05ec36e84a1095a0e7448d890d0d8a10648d48eef1dda11ca214c4a1073a0e7c214843b0a3b024c49344ad8ae20aa2239c5950b3a48c2214c4a1073a162c43e87bb243a10942138dbd275224e4057863f09021b1453f4427869e1eec90e92f91b79050e250839f073a10ec0a184a501262432212c7bb243a382c3bd4421873a0e7c161c0930875059e1ed8a71084216340b3834f073a21f43dd921d0ef64ea408d86bf0a0a0b0a210c3db14e2404c250834f073a1eec90e8dbd127202bc97c863f0902299a1ecc3d909fd106622f845d1e9d0fae929893887bb1eec90e877b09c64ea21edc199120d05ee1ce83a30ade05ec1ecc50105d71afc08d8ee0858750a4536417b873a0e8cb854167920e066417582c314ce2354393839f0726009c00e8015004629c42c5887d0f7648743bd8dbd1b8a4ea449c8035015e116c05989870c7e20d426384cd0d8e279409396cd27aa1ea49d0817b02ce3e5c3b942eb8586299c3938a6f0a7e29c42c5887d0f7648743bd8dbd275224e422d883509c214ec53642c385d6128416185a114e2162c2c383d910fa15d43dd8a6d09c61dea1ecc39d0746162c2c3887d0d7e1eec3bd811b09c6141c53642c385860bae1ce82a90ae229c4abf858a85870b0c53882d38b3e165c0b842c389420e742c7858710fa1afc3dd921d0ef636f449c811b015e18fcaa486c514d90aa61d0839d29ca11fc31f8173815e3d3a0b8c39d1de63bdc2c9923082cb010473341058b52411a04dc1ab0ba2104400a93bc80bf1344a45945480af1b64b7c40338a0251d4281400783ea4562001c61910e9000600380031e3a00046cf80570066001c000956d05463af49518429084e36bc1038f3a806700046cf8007006617dc45c85570aca140c8fd805788ea11cc02b40338002367c19b8325006647ec23a809a80670004ab68325066644e2003c0012ada0c941998179000e1094b6840078066000c0038f20806705e4000956d064a0ccc21590d72e8d001e0018033000e3cba019d7430001001e0bc80031d720004b92956d1b3e0c9419986bf055e13cc9fa91fb000e3cac30987191e61001e30f866f1da5000e000956d064a0ccc003800300664d242798776806700cc000972500be186c30c8105000d017e019972300bd03961a794f68067000c00380010bee155c2b292c50065000e00091fb0bee001c974800301ca367a079c1ed04063a1202fc0070002017c217842d1e75017e0038003000255b46cf92a327ea017c098832506660abc9a480e58cc63cfa02fc00127ea4a8c00385f70aca4b1445c817b07c1001e000800700be03949ff80012e4a3c14308817081cb081402fc0012ada039415180071b4a36fcbb4805f1b65039600380010bee06a40728da52ed25b14bb78db281cb001c00080e527fe080475a400787a2128400097250bee0e743998731000e184497e80f3088200046cf84a121a64a8a079c0012e4a001c30893b501e6000400397250c2201941028f5a81e70f44250873300020e7439885f7000e4bf4b928611000655b46cf83250e5a1cbc1998db70cc61a9c95191fb0882150c27884f30ee20e3c15740658b465d4a003c3eb00025c94003806501e6182cbb540f3800607ac74f8ea30fd21cac6ec4065866e0cb46cc8db30c1609746dd848b049e188c6454007840a5dba001c0010c7e0e742fb800300ca001c6d984a10e661cc40f697651b31001e03280011b3e18fc19b832504825c940b280070c2e05cc0798f0482e7001c0008d9f0c7e0cdc192824105c25c9430b806502e61234154417380025c9400386130c2e367c31f8337064a09040b282e102060574196833704b6157c19985650a6a0bb4597817300ba093456d8b650282391a0b9ce051bfe0b0c71140078c7e019400341658002367c20b964f018e4a8a032c0011b3e18fc19b83250482000cb9285fb00a60fac2af832d0e5e0cccbb4860b0c1a18440b2842f1b2e4fd406380952c8e01bc9a782ed02e60194246848b1c3d05ce6a88d5519ee4cec5f141659b4a36ec6cc862b0916093c9b19304820b157c196872f066615940ae82e32e69000e31f800309420004b9281052ed2) (ReplayFast.packedGroup 6 0x12ec21d801d00461e842b9876b0b4e03d42be83410fca2a744b889d701c20c0c0ba90688fcb0d9c3e888cf10321f7e18183848fa351843a789c70cee2a4a3d0c4250f3309ac4e9479382d217523bbc5730afe1d842d3472b951e21844d5462d8c5a0f6e21883da8e3b15f429546ed884a29d2339d24b118918b61cf839d097610e2303c1f903c244aa2ffc57d0a5917ee1bb92f08bc3109456145d5873a0e8c9df45938ae615f42d344ad803a008c077443187e616f42e2839f0b2610c41cf8593073a460400a801d095a0fcc04a8401021246aa2c9c015003a12b41f98095073a164c08485d48bbf08a482645d58baa46241fb91ca8bab0fec1fa91948b270fcc2e285bd0c4d12b61ce839f0b265a84256869d2e21164e25685d50d3a164a2eac39d073e5c422d8c3d3147d16ae080825e8b330d44983459795561b245004593873e0e74b5144ad873e0e742568fd51fc20fd47f444ad873e0e7425683fd08064602256c39f073a46241fc91aa88e70dac946446594f229ac4aa848d0916510a212c09b02ce05c60b8839f07420e8c21283d90b4616442cc83f51e263c5c2b64425873e0e7423284250b2e18b2232c39f073a16d425084ac884b0e7c1d0839d074611cc852859b0b2615b20b8c39f07420e741d1817109421094852859d0b2a16d4316856c884b0e742d185910b323bdc7799230855310149f4416782ce026c1f985c50b7a0e7c1ce82a902ee10948c4918107f6189c8ca442587e617142de839f084a0fd420084318c4e46da212c3f30b8a16f41cf91ab07ee189c8e542a982ce026c21283f30b8a16f41cf839d08623f4c7ef83f7055110c61f985c50b7a0e7c21883f50802189c7f1443187e617142de839f073a3f441fd86271fad10960b3809b07e617142de839f073a10c4212887d0b1e100c1fe84070c4e460a212c34f073a1eec90e84251b7a24e4057863f090224340cb89571476175422dd715102d10c60b3834f073a249c0cb896514a6175440987bb243a36f449c863f084a02bc2408a8a884b026c1f985c50b7a0e7c1ce842708b645fc1ff82a98c4e3faa0b3c09b069e0e740b382a9154a10c42328927020e04042d5819712ca294c2d8842510261756100951c8b630fcc2e285bd073e0e740bc86272d8116ae00a802700460074543839d0b562a5c2d8869d0d323f74231900c8b630e7c31090071fc63e3434a8497200116ae1cf839d1f023e1c7bf83f70d3a3e12232c2a90972249a1f5c3eb0ef510c61548109124d1086b678dc487bb0c1cb4942a98942059c1ee858f10fa1eec6de80af243a24e431f877b02360e749d486bf2a920aa448d43dd8552026c1f984c2855312e408381670942007401581970552163443d887d242e487491c921d127218fc3dd8dbd0ef60d3c39a8727073a0f744ae89452c3a10940bc96cc87bb1eec1c992d70842064c06f83dc88430dcc1b5836514c6283c51d89e313721cbc9148dc513090f760c8810d0b5a0b4e0d281a70fdd0aa61a7839311ae256451f962706ca163443d887d110e485c3dd881924161dec6de838500c20434a3b85ac82cf12841a781670b1e544c43e416782ce56bc250834f0b9617142de8027003a00542e68023124e27ec08384b9150e2a5c22382a90c7e19244cc93d5139a0b4c45a942885a7485c96b89648553119449c41678942026c1d383dd10fa163c49384b91515026e0b382d30586249c04d817b897e108204dc2d30586249c0b384bf013605ec16982c3154a0f7445482a902ce1cd42de839f0b9a0e7421884e30a82058473986dd156642dc30f91b10a1e1c72218c2d3058605eca9242c385520b0c1ecc5a10b4616442cc8f331e6e48c2161c16707b20e7c1ce84bd05850f661ec84308b2f16947a244adaea23d22218c17b12350f662e6873502f616f436e82a90d8a47dc2d291d082f7059c1ec854302f50f661698431158e009c00e801500460f642ab85590aea2a1c04d845b118e0b4c2e585c50b7a1734a0f8a230b2e273425688b5117e1e344b28dc51eba26622cbd439152d0f660b3854707b110c60b38547086112b62e585c50b7a17344309239133248a44fd443185a60e7c1ce83a3084a1f1c1ec855108622acc295949b0e0e04dc511896506d606421ecc39d07460f62218c50b05a6249c1ce8167003a12fc04994da85a70aa42c6843105a6059c1ce887d0f7648746de8939015e18fc25984808863026c218887d08b71eec90e8dbd08c624e2218c2a90b190b4e154858f0136059c1ce887d07ba116a04dc2a902e20b4c2cb82a902e20b4c21880af01360e740b3834f0b1a21f490e8939285218fc240845b895a29fa04dc2a902e20b4c2c680b3017202dc057834f10f621f490e93a9127250a491c86c108b6190490e89390c7e4ea42ec87bb0ef60aa41ce843123261c9c2d5809b13225b349ea838f138609ac51f409b873e0e748bf8ed71db2172c2e285bd0726173442981110b623e8c04d911b034601ac30494968b6304440d085e10fa21dcc1eb88088b5716f400a81c52b9a25ea218c1670b5612fc21845ab855205c41698597a9aa36f2218c2a902e20b4c218869b02ce02bc259890d0b1a21ec43e92170b2e532ca824597a43a48e447a891527aa23bc96b88e08a3b1b142c344ad8a8e1092218c39d055205c41698167095a10c42c791a510fa))) (q (ReplayFast.packedGroup 6 0x4b5c4ab40278ebe270c013893724e1009e1ad8026926f1984013c98d04da009a1d7c0270682162c443881913ca0c0c013409b804e0d04212895d126e0ebcb89881710ae220c04d4937804e0d0422d897f136624da4bfc45b0ebe257422a80270682462c4d2897f25b626644ca965910f925fe013918b0682257422d89a52e2625fc4d9d4d71b8926961ac875f0cc249c42a894c3134a1d7ca6192db1526271c96b8960934b5c4c4d983630fbd257601383412316142c2c5887b10fa221c43287bb103248340c48dc52e26046c05789a50ebe24dc42c835913de198493893d50aa2257438893ad0eb125762e2801d03b60df413d8307266a0b8c3748137241648b44ae49ef802a25fc13d83072a5924de3af89d312f60bfca8e893693a70d6c27586612be2582a4d2c02706825c4c212918b003a2694514809b0056274c50082ff13cb547449349d38e5e48a44e992d7124d2736181951c938710a44598dca933b14ec6f14999a5b62a4c5418883894a16321d7c39f07462ae45148581029e0eba04dc4251531009e0138197013512b61a8830b260d026e0138999097e1614519843112a6026c2128a5b0ebe267442c85810a95026e4a98027133212fc51984310b0a12b404d854b0b02267204dc027133212fc51984310a7629340138999097e28cc51f83d313c612b44a984b91476111c04d85bd073e0e742c4887110f62204507921724ee20c496b8499093626e433780d708ee220c96896c12c65266601381971331001e0fc80069333254c4cc842514b526660138999147e1d7c2148359147626742a892710c7e19846e989849333026c4cc84ad13c616f400a899d0aa207147d181b309c626124ceca3f0136530c4dc87918f224b5a4ccc09b14b608744f144ad93c6026c3af8a5b043b1b1c1a492830e6d009e4818425125e171400e8999004e077434184ad04bd009e1bc8355260e1d9cacd8023002a5bd4066872f0616172c2de8027002a173401181c5050a0cec10e8661047d26661aa8309260d0b0e88481e12279026e161809b12065bd44c8c425125d262e2ba850681370b0c2148197147e296c253809a924f10944b542c38586249c0cb890c92cb0c142cc4927858612940cb891485870b0c51d48b9815e5b6a454cf2d0721178600093bc89eb1b2491744eb86b619843a044e386b651321edc9270bc20f6c214c4b9074315e41d043db93220f6c5298429004e005427589fb05fe138c552960b026a1b240bc908889c717841ed8a53085200540138023003a2a1c27589fb05fe26441cf853b0a8e2acc53884e306b626740698a9701720f4c819816b2029138e4c885470bc215dc1ed8a53068210a40c387bb102613ac4fd95a9158e1d7c17f874309ea138a275c5e1117213ac55287bd826222a2275c42907b6294c1a08015004e008c00e8a87030e1eec40987bd10be1ee490985e10b9617142de85cd13162664330896514e20e9c27586bf0e821d7c56383672df652324b2c42907b6294c1a081870f76204c3de885f132217842a08ab3245e0c0c35f87410ebe25941c24991886205ec538498b87b609b45294987aaea519c27348b7916e5afc7e4496586ce2b1a48dc5bd0b9a1b7c37188f58aee23be3b686612969236e341826091b31db442c48d7a44a5472449c36711252356182927891730d642f0489583860ac23f2c3510fc920561ac82ae89c70e7c0bc839d14e205dc45b85c5074614ec2bb850715662a5c1e99343229d10a61ed8a530606225453883db14a6059c561896506ca0d04214817902ee046c1cf839d074654749e788150f12138c55285770a0e1afc39288b79f860ffc202913e89c725941ed8a530682547440a87891022485c01a889514e20d94214817902ee058446d8393023e138c563954d0322018404c92d32b3122a61ce83a30db215dc28344e3873e0e741d184dd0a96160429a86e90e461c847e183ff09c644fa44ac3db14a6059c561896506ca0d04214817902c2046c2a0854715662a9409289fb06b20c0ca8e8811102a485c90987891bd651845118ac704f60df415790550d7e5782449c33d2b4656a2438c27305ea1bd4164484ba19e07ac7d54429886210a45384849873a0e8c416c5770a0120a6919818690471b1436389ee9017464c23190488fcb09ec18282ae8f430dd41714799884a2a342e585bd002a0e7401180d30cda269405c8dc52086415c3dd845d26b11e4e25294ca8e3b0dc4a3646b186ce29ea316c1370bab1ba429843db832e249a161c4a5147d00de0cc80370336240a01bc3db097600dc3b2857f0eee10c416194c30f3100de1ed839f073a12ec21d87a10fca00dc2ce830302ea45b201bc367073e0e8c2128341006e0c0c1c2881124265234a3086e90e3a2ae201bc34107b612ec1b3839f073a10ec31685c50b7a007400a802328ca1dac0e185a70afa0e8406985d50d161e4c405806304be077415b837b04c2082419783210e86582c0b4954705de0e144088037242651844b04037850e06841a083670e520e4c1ce9547006e0bbc1c28811242e484c40281910326523408986b100c21df4136800b01b62642405c0fd09591e4e1ed839f073a12ec3c9843a8bab1dac1ed839f073a12ec21d85bd0b9a49c439f816906b2175437143a187420e74a6447e5884a2b2ca32826d13551e861ed839f073a) (q (ReplayFast.packedGroup 6 0x25542c58a7b10f61ba40b89213029e25642539439127e0e748838944873b0c1c9ef409b802a00dc00e83db0742026c4aa896111265bfc218894512d61ef42a5409b813605ee01b801d07b61ac41d0409b8136248404d801d07b600dc1d096ff157227bc1b3858b2c2e592c43d80d7026e484c3e8837b0851026e3788036802b0e8401b8367003a0f6c394839f073a0f64232801502f6151c53d858b28da026c43d964b2c2e16c424a848f092e05b4429917f2122143426f8aa08b6300dc3788a92802b007400a819c88cb0f641d08037073e0e742a0843b08ca52344668857003a16c2232c39f0dd2057429843d9803a0f6c1d08037073e128425f858d10f6484ca4686e907b21504298862d029e05c21ecc9210742523c01b4171806e1bcc4a5409b806e1bc44b0403787420d0400e83db12e2026c2c5401d806e00740b84037806e168c2e54171920e05c453c401d8b8a173401b853f0e16241c00e839f02e20f644aa8a6f0de251145358465091e471a48ac4a12895243640c890386825c4a474c30720a922b61e991b28b9700dc29f801d0b951c460809486874300541d0890707b61c440138a628e2300544a983a112061c4443d92131afe05ec2a086f114991c461d089070b63162c1ed43a1802a28cc21888ad14c60e841ed853f0a8a293452286f1098e254c6bf88c924c616c428843a1802a22b45318a3308621c4429d8a4d0de20e8453d4711802a22b45318a33086229140bc94df0b16283c43d887d24261eec474837b0e2123a600a957512a6278c13d8f68915b23a445649078a9200da481c015120523a600a80370a9205c451945cb8afe172a470c58b0ed21772214c887103221f43dd887b2426007494485c50b9a1c2c00a8429130a274c130948d065e27bc17382ef0bb922b601383da8c5b485c909920b0c5a52323ccd61704a251b2395c57f0ea91c4651f9439137117761a085a88b971d6c3aa837d0e2116f61be875a884b0dd4212402386ee495a00ac1971322005401186612dea1db4275891b06a6065c1859433275a0e422cbc763259d10961829054838f41ec0f281ff226d058e557941f142d00560cb80150942066c1ed8425125e23a46e589a51219050e456809d83ea07e40f09110802b065c0cd83db073a0054aaa84810c7e5bd44748a5b125d005600a85c50b7a189c4704015832e050c3b68015013a16f40e18fa3002a008c0699049045223a20a1c0150046034c0cd83db004e02741f9814311c210dca048fa302c6172c2de866d03ea071a0b1c5c50b7a0e7c2e6839d02c60c24185816f0e1a1b7c28285310b2e27bc8ef41c7803a0e748ad903522ba45042ee8c4c828702740cd83db0f3200542de81c31f4607dc1c781f51f8902760cd83db013a066c1ed8027028600744708437120e035c39586a50c7e071cb4b8a9d151e374c4d5472b83360f6c0a188e1086e241c06b80270eda249c8d6858b06e621f4565921d0e55241e00a802301a6042a470c01d0b9616f435386a30eda19b20a1c19b02860f6a405c33713c911ce1fd84071fa1059e9258860803b059c00e819907b50e8e86281eb1f41059e00e83db006e05c42a48906803b19bc00e8167074611ccb59890288e7059c00e866f11c10e8e0b3801d0cde065c4e14167803a059c3378a3b038f25642528956813b24342528914803b009c1d18a63003a1db44ca401d804e059c5478473004e059c54781c70b8a16f400e8015073a3cdc79989c710164774345809c938f071c7998f37004e0e8c53181670b96171400a802301a6265433089c70d110e8e01383a30d1a281c2c7887d0f7609ac13689d713565aa42de801527aa575a503c02702ce11cc54743a3804e059c54783a308e7129454e43a3838e17142de801d002a3ccc79b83a3013b47640f69129277a02721d1c02702ce2a3c2c681c710fa1eec1ce91930d16477423196a6838f009c1d181c714c611cc4438819140e0d944b84a0794c60d043ef49d3951e37144d54473894216321d1c4a10cde38c40e384a10cde5acc4a941c7838e1a5434784a1004e19bc46a83a31bae0dcc1b6894a874723542e285cd12e21c3446a8a2f073e0e8c2398995026e0504a5a8abf0aa214d246ac35111a9071e0b386950d1e128401389d3140e071c10e8aca93a719bc25089d311c3065c47049d38942009c33789d314c60e846eb49d38cde009c25096b3140e0cf417f89c52a3a25c20e3ca8f0b7a005401189d301a6071c4d580b920ae29b6115902a94d344040f690d09387375c1b383a186e6254a0b3c16707421a544e14167804e059c3378a68943b3f7450e8fe694d326546eb8373124d299e06b944294b70d34529c7870e71059e25083a1004e19bc0b38acb12d628ee1b9946c82cf16140b34a2981f200aa511d2a10eb1208e4118a2323fe1c5c8b94a238e2a1c6c8be4823a2f6481438c91fc8b2f208c2cb4985930a371451d4a1d87ee401a500c0d713f702bc08549ef943a1bcc37a8abe93cb000411e49c7842216f400a837706a60e4411e829b038926fe0578184934b53546e24999869608b40c44995884a2b2a4c6c001066e0c9411e48e19bae0dcc470497f84f654b22d8ca4d0b6228ca4aec3ff1fa524de10888db86fe236a1d7c0d70942589a04dc88710322732013d18b01360ebc3af89c3004e1544a6189bf14fa) (ReplayFast.packedGroup 6 0x293652691ad0b160c3c1b9836b10fa3be46884a4d95ca24fea6f8ad2804706dc2f883772792008c31a860b127d29163f68509004528fe1bb8351042208ec0db8a2f244e28cc4ab92292a4603a4b47819b02ba025492280d7053e4f542f88e4107224c1c4548ed30d362344011861b0a624c8c51f8a45149a296e56d84a515b129361b591ac948b2cbc2528b2c947f2b845bd8b352ab65112519c35106ee4f541c8868d053b4c7c03b802280930844517835106ee012474e95350675012651783771dd208441a883910092241c3488377042228cc9078351145e0a7419d83b5148a0124774890707221a5451f4a4580f201fc12d4a3f842228cc907835106ee28bc14e833b076a156451f856b08fa05b4a2781b90092110409883cc947f0ddc1088a33241e0d44517829d067606040cb9432947728ec51f820304023e9a51fca3b21b608147d04a3b83ea5582519c377145e08441a880491dd2241c3468390945f0d44199800105560ab4398872d02d204c436e96892769202e0008337101608ec3468906942f005c00680cc9427050417a86f506d6488a412c8250321284613d9498941f04c490f4a0784f60c1c15749ef8e4e20d24dcc9b90f71194e10c865293d3486496b49e58bce49d24f1c98f0eb1276e38186fd0b95275ea3087c10bb9274e3c386cc81370844944825b2486026c11d440f8a1e103a414c341105217724e3c5810ea9270e3dd921d0ef648ac39b49c186b21d0a4dcd21725ad26b62bf85730eb2263c3ad49abadce4b5a4c3c6c705fe22aa11ac125130d08ce119823506752696048808b005126566cf9669090126461588d9f2a91263e30992710c6a17324c2c07925391fb631a86150b950ae608982b90fda1ed40a2497b8902364c7d14971916a22fc90b878d032616b63bd85ad1b7925ae2be824492c3051c0a580c4802b005471c4959802a59f24abc0151ec9255600a8e7692a70054aff494b802a385a4a2c01523e924fe00a8e6e925f00547324927802a3a3a490c0151c25246e00a9494920f00544e043b5802a0ed2470c015131d234600a9492915300546ed488d802a4a2a442c01529c5212600a94ec8fa30054a7d47bd802a53823bac01529091d1600a905c8ddb005498446ad802a4bf2300c01525a9174600a87448b9b005496345cb802a1742014c015005117161a888a88b6b4a6c2e084528b6316c483b848d237516c6245848f20d915a6039939e82df01140e240f3981a308c0708b8080cb01940b7861f276a05dc079455f808e0f220ebd0f705ce075a219d213287103ce079816f00ca10cc398855f0e5e1594446972288674a44079c16f00ca03ca218c2f12ae510a62af872f0aca53fcb9a43d98dc24ca428040639e0e018a1cfcc25017233420b7c06502de0a4600082911b3a07d46ca4291800207dc1008e6282df0f64032817702d205bc020810325c200042148e6c82df00041998065064a0aac1cf83370ad2155c2b2823b0d2e05bc21884331b2e14042d885e70522307c61283a71dbd0a4600082908b6315942ab85010e5a0004199832505561cc4372869d0b620a461488e631cf20a3c71345b1983e25e4acb85b48523390c14682911c5910ce2ab85650ad20cdc192800104760ccc03282ab073e1cb40b784311b2e314461085012b5e312a218c69d090510a60fa81e11d090f66032843282df00040b785b11ce905be11582291be1033e0008337064a08ec9b9880a80cb033c0b78065073d05be0ba8205000207e46ca406580ca3cea067c015073e000439983370ad21cc4192855707b206ac30885d10d2e4d0c2f486910d3a08f423e842902de10c406780651e7d033e00080cf00ca39b2067c22b188a07dc22e84631b52033c6f3443180ca3b7a0b7c5570ad211f42188ed91dce1714067816f08c237822e2cc7125223b52218c0150aae15a423e87310e6606ac2e885d32b1610c47928f2f1e621ab479580011f4606841ca862b0c021dd444890ef1bce07dc0678da888630fd420184311b6e2214784443188ba05bc0328dae82df00042ab856502de033c2838431045616c61168dd488630004199832505661cb46258c5125de3082214c3d9073e0cdc348832d04c254640388065000239b40fb8dae87b30e7c03283d887b707840fb8d9887b33a5c00081e11cd90e86306870a873f3d240bc80011d0207d476843938b6e1c2a188c4d10a6e13fa0bdc01506f6084413d92291dd20604a9a955d005258ecac74171865e0c84155416380a6367c9ea93b0818b005405f80c4813700542f8898e806f00541da802a804f009c01b904708ba410201bc46108c64622013d1cd209a117c8cb401d86220e1200ac01d07b6009c0bd86e902e20e8400e83db006e0e7c1ec961706ce592c09b858b110e2064440883110fa1eec43d921328da005439486f301360e745088163142648342ee84a7092a125c38c885309be102204dc09b02e20e8400e83db006e585c1b3964b0b1621f43dd806128da142c1c98341241a06240868035013209440a288d125a50f6604d80150a7604c421888490dd90e7e1ec80370de60e7c4ed43d982e200dc1ec842908ca0e7c4f44465a872485496b4429873e26b21ecc171074200dc00e83db073e162c43d8f5d04da25ea1cfc01d07b60e8401b82ff11c105c604d8015074200dc1b3801d07b6)))) (q (q (ReplayFast.packedGroup 6 0x6a44ad8971063a0bbc0f481f52d4a050c34b90d0926b06ac00d898304d625cc09a893513520d044ad897106f60bdc4be4971954a54724adc1ab035a097412d866f14cd25066c0954c925706ac545891783c207e489b4911835606a447cc3a303c207dc7d7402d805a006a14bc2f104e60a5a09ac1ab035a04d2478c35b1bbd23ae1ad86612d4923960b5963691a7049417f88288dcb15fc3ad42c3835606bc37486f30de2282c524814f06f60bb20cfc68f04bd004e00989de826b0dfc4784025869e0bdc1c2401393fa004c48889d906c224aa010c1ab035205e40ba96788027004c26e802113ee27f401282c306ca067c17781352cea29320cfc01309ba27f401282c306ca24aa09ac1af05de1c5c3588dcf14050096469819f1dc24afc45a921712820d940c9920b00c204344b84013804227ac00989f7151e27f2009c025002604d44f585bf0b9e1b9417f88e5154e235c4ad48e5824a42240bc909e871b1afc1c648dda966169a010c8dd0b8e173c01082ef11ca0c1c47c8917141e1afc4eb870d0e920d0453f88ea93af15f4af7491791ba0084472830711f20bbc1a08385102648740cc891691d72b24555826b13a1239617785bf0b9e1b7c54e89eb068223945538a7f06ca256a472c34111ca27f4aba95d30f760c549fc48e5868229fcad783651281008601088dd11ca23ac181892b868206a41c28a7f01ca4f3c409822d2b9a2912488c2ff05f22762475c5bf0b9e1b7c4fe82ff11ca0d041c288130f7655d4553921f02365b92472c36506ce2864555896c8043008418e89f091bb24ac4eb88e5155606a40cc8a99122223ac96b88dc953357343e348e593ae2aac472819911d52396134819911c928661b28363127527c61ab819929de59c2495c1991255275e50c8a9906ce173c2e3870b035606bc4eb82ef05fe0ba41728137063a00844a089f128c24854aa94021835e06a401049d795320d9c55789d715692abe54c8367068206a45598a7f10521afc363811b155e27c2559c36713ad2a662e785c70e162b2455981ab035e06a417782ff05ca2a645014ab386822acc409951d12d92ace0d487bb243a1dec9d4923902361afc5018aaf860e0ac250cca19157628ac4818811242e37ac4b64a1986ce0c0c2ee881124265184a0f8a18922f24aca138916952f15fc54b4aab8afe5312552c811242e484c4ea4aa190265c4a455c6c511552a760b5921e95330c7401048d786860bfc46b9238952f1d9464c4a8f8f0e4afa541c13706ca0c0c4124a7faa060e12536c14128a525e61a0897893ab5534a9e94ae93631ee46e249a18af25bda4bcc385279e204440b80af242e215c0c9858d01ae1284085445b88b60e1247cc36506c2251a478c68304b91e862be85370b4d0e3608d921e870f006c47f4221aab2177200dc01b06ee0de41c382210616006c2e7837906ea171c386838d035606a437982fb222e0784870438d80360dd44be837506ee099c4d8422180360ddc1bc8221070f26a413389d48443006c0cb837506f2171c2e781a90e1a0e1c47888f9044223921c5c251049e4192110c6f3068a0bd498d822121c10b0e3638940805712cc714401b803600ac16181970b7e173c39686df035229fc47881b31cf10b0e0d4802b0b7e173c00d872d0dbe291473c81ab03c23a9a015c01b064a1cb40d781a9061600861558131275d006e0d681af00360d54541401b80562a3c0d6801b035e0e2c010428b835606a4161402b951e00ac3d08351134216fc2e786df148a0d444bc81a9071a3b848bd910902360a2a3d0ca8f0f4200ae0d6801b035e008619d802100551e861c68a8f0f4200840d4822d14d92a4e1168a928043004c010810301952a4e1159028951f1e84547835107162a5c009802115252a5e2df85cf0dbe06ac0d48a4510952a4e1168a93032e032a549c1ab035208ac1d181e920392a467d681eb21a12a3e0d681af15070cec0cb8a8293d727ac4fe86c9154d29f60d581a92cf127ae36386c513d51e8604787a12489212e53e884a951b43240f690f0950f06ac0d48a86951706ac0d48a68950f43fc0f690ce8f430d441c5838d150e2a2c0cb81a911ca05740d987a111f20bcc8714a8b871606a40d58143035a4334345825d032e5ad2543c19711e12a0e009801b0042032c015402d835a06bc1a996a5005a0cea53fc92b0d8e23c253ec1f703c23ef2225c353002606b40d4802108965a9253cc1ab035e417a3d0c1ab035e1e8253ac36506ce25b2538ca7114ea4244201908a94eb0fe41fe908c94e33e4c7c883f51f2929be25885a694d709b44724a638ae6326425b865f290518a631490e6949b171c0d585cf035e0b8c174837d0e1529164bc86c7134128fe18e82e294671934519875b0aa2157493883210c7928ce18e832924e2155431e47af92421eba517c703138d255e17895e6876b1a0c3ae429d8db24f42024cb7b0de62cd2011c0232a6a28bc1bb8ee904220d44198955d120e0e4402482ab0d220ed4a27841e804728bc1bb8ee904220d449228e4100460a7490781b9009622a4483429d86ee0d441c88049004608dc15882111c8217b4470868d053a4fca470c26111c2096a011ca2f24520ddc913821106a23904922839127aa08ec31f85f1036e28cc4ab952301ae03a45228023147e168c983876d149a2b845bd92c91669) (q (ReplayFast.packedGroup 6 0x664a3288e72782371253ac39b0732153c3e7819094df0d0ca8e4a6b8ae229ba520c7070a6123a6520854914ae2924474836506861c9c1cd83990a9e1f3c40c87c3032254743bd813712320bbc08d8993812605f2474c8e91326295a52fc44f0b95264e25d87270a920e6c1cc854f10a2206445f92bf2bca48e435f863f1cd6264c507819911e5264e54089f310c204c44c983571206281c50d4a57833606644804a49872a0e6c51bc6c525da2312436c39b072e0504289886d0f9e37aa474c39b11d21bd41b58141182923a6474819911f523a61cd839711d21ca437885111306219a474c39b072e0e645208727106a21444098867117e144c288813703361ba491c8a3714c227841be88e8948306644964a3786860d94b7e49f186fa0932423c0e1072e0e64250849b108e1f3c96b49df86a24c022b4c6190ad1181e3038a8c93b71b4c01649a996be12945b449a584220c7c140823d2486012c014498f931e46941fc91c0931f10141ff91869283485c9098940902b09ec40a498387320e6c41a420f834a088c107497d8c46110a4b6c5751dc24ea408d88bf270a4e4a4b0d6b727712566331926092a7078c85441ef83de3f1c0f290d883df078c0f78fa4929743240fd910e9257013c6dc492186fe495a04dc5ed0c6e00b2009c0130135246e0098a8a9223004c4b648ff802625f2475c0131305234600989a88f5f004c3d748c380262692454c01312c11fb600987ec911b004c4ed48858026263a126c013049905ee009817a818b004c06240038026000a43ac0132b2d212600989588d73004c35c47d18026254a3dec01312951dd600989208c03004c48d45d1802627c22e7c01311a1173600988a88b97004c44645c7802622122dfc01310910e1e00987d08587004c3de423380261dd20d7c01310e906b600986008357004c2e841a980261732016c0130b9500a60098028804308cc0e1401b80a62a62009c013070e065c00d88eb13bd006e0168387035606a401081430036171c2df85cf035e0aac156811b02621afc36e86270eda1d7c0498a4114ea297c4618a490a8229f2016c31d064a00b40d581a90042050c00d81ad0d22097416148eb870e06ac0d480210286171c2df862701260c04488438795920e1a09ac02b0ac654ea00dc13511d6006c2e385bf1256189c04988fe936f15e4ad248ff835623fc0f0894f83ee3efa47fc1ab03522a423d1c1eb1f59006e00d8a6b11fd07d63d181eb03ee416a09acacb035606a409a894f03d207d4868494f835606a487181e122311c7e0f481f51f3d0b0e161801384da004a161c9b704ce004a09ac2c3002609b41338135136d0b0e17785c70b7e004c495826d04ce187c3138a5714be26dc1a6894f058635fc46388c9243a1e24a1488610e3e290451b86bf1bd23092625c4a70439309636389de983f1e340c44c0d81ae51e253aca7514be0dcc4a74acb80362b2610f801284c7098c564913303ca3ffa564c1ff03ce3eea563c3590dc5158619585610eb5071e0e3907b21a207cc8804ac38ade12ec2a185a6957f5094b7546e586fe1b9255dc1cb20c92ae6a0f87c112052ad626885370a5d2ace6cf804f0a092abe28496c28c6b51cca5c87548bc31a9c31a86a885bb01c402285f50bc10b6616e82d906752a9e08680610ee5223e0308099111d2a9614094b6953b179c2f2873e95330a8c9f14a8f821a0afc0a24a8b82fe1dd4a9a4a87847e29e6ab68480800f001c7d14a6d86f61cc494487330422096c356865d1319026e1bd821104b6073c396835b01361dd40bf958c81370d6c396837b042254d4959809a94cf0bfc22d4a458b0229124f5c33d13d500ae2ba802a846700041194a638ed6298a14ec53b053929361b58a6c89eb049427a42a988020aa2522c14f2b951e9600087a48f4315bc3d04a338ebe28ca4b5c53712d528ae1a99568876b0dfc1da43118ade0c4202bc35900ad28662bc96ec9417179c99549278652249a501c001279905be2f5816e93fb000472e49f7800236524f8c72d21e927ae17894f493c70d1cabb49d986d24c5a26dc12d1dc90cc619884da93af0c9cb5849d182f25b624dec5e5137926b62f29352924f0cdc49349a98b024aec32989da930716044ed875892fb16044b6c35506f225b24b9c2830d7925b63b189e30b2d259eac48810926b1d7c863444b8502051c993424d8ec226b211cc35b0cd6511a04ec0c72385004e49a844b002500961c5907f049a44ea009c025126a06b40d4809d2d4a08fc907835b015e004c11c896d14ad08e600980af04720d8c49dc2ff279d08e64b689d0813b009449a823901390a2e39695d8847318fc0d681a90cc209ac4e88f4f015e08ec1ab801311ae24ea04ec935013a1984057863f1e9e295a04ec935035a06a411d893506b6295c1ab89df0b7e06ac2e781a90dbe1b1c145884b0d2e05d404e8a86804b24d40128967129e06ac0d681a9047225cc11d4239835225f431f80af04723d3c6ef8a5692fb253c0d596a512e70c7497d813514bd25b6abd8dbc92cf24d4225c19708950096012893492b70dfc19d494781f208ea012c3410352256c478813512ce29d44b695cd118e204ca468025070a1ba44a382ef14f1256e09a895b035225cca8e88f1102657345644973835606a417b81e903ea0bf45158e5d1cb648a4501495b8356) (ReplayFast.packedGroup 6 0xc5c189858b110e20644f5887d0f76061c08d8397073621ec43285112c9604dc43f8789110220c402b89f32b4e240402b8243072a0e5c4fc82ef14262864518862108121c9425486bf134228e250cc395072e151c0498e951dfe3b746d681e503e61054ab68e7094270e5c509854711423bfa509c397113a05e477f49f98dd20e5c1748993113a1d7c78a49938a8e264a4f9c313062e1f7c4f049eb92c6298451695a700ae28124e5c24312c629244e58931832e24c24e5c577072a1d8c4688ef509e23d1a46fc19711bd258e121839b07321ca487d49258aee06b439f47d984860e6c1cb87d90a21162625385888c9b2a7c4cd89f2851f491c2df9290848708d46268a5104862b14181828f10221772147c23504862b14394839b0732214a121c235048624945284243846a1934551824315620a3c560839507360d044b18365149a28841be899b13f20d6413d830713961ee442d818709ca046c35f8a0693970e6c1cb921710ca0644855851093370e6c4b648d186aa1d8c3a1464d846a0a3c560857711a229441aa87630e86216436789f9046a0a3c56089630ec60d543a194b50bda18fc1218ab1072a0e64b7a88ef0c9a171c544899b0cfe02e43d7846b144220dc3ff8a1291a308d41478ac10aee08d41478ac10ebe138c136899a910b0d040a08824907f0df437f875c848708d41478ac10ebe090a3c7c4d71d05090e1218581046a1d644e3837906fe29444e5883f0cf61e3a41fc235051e2b0413484eb13351e3e11a878f1546090c2c0875906f2294496d8a21138e0a3c56086bf12ae27e433f82c28f1f08d412185810eb20cac18e89c7051e2b043978395072e13442bb874324e215b436a86cf0fda295c9c544e98c6e49c2121c2350e0e288437e8703051e2b041ca839911a22a8c12193150cf6223427489f906b25004161888513361d042bc834b0c7e2a2405c846b271a20fa274c34704e61b2417a81250f1e13a22cbc27305ea574a121c23511a22a8c3838a210b020a3c560859714a20d0455a836113d615542bc8a8912064f3c6c48813015e266c3dd9575030e27e408d8243042a195431e424386b61c0c44682c30cce06e412149eb846a16041478ac10b2e294455a88d115461c1c5108703143222341b082351206204c3dd957513f22124332866713d5286611a828f14662b024f5c99b1b122a22488c67b1465234611a870714420a3c5608581122229441b08ab50aee134437e870312c62344442931506460d6ca79899b035a22346c4873f0cca2a22468c2350b021ba43838a21051e2b044888a51156a0d04a8e8811242e0d842bb8a9525ae064c4e580d706fe0a74a4389f9133627ac6c481c915120994468832114310a3e11a8963152a08d46268a51069e1c9c1cd839910a620d43dc8811116a1f1cb53877b25ae02bc4e592bf2a3a1ce4147863f133227e49ea899a89d30e541cd812509d1313611a8924984b12d4abe4ac9842a084ca0846e38bda1b8a442c753110924960cb8924956b08d417782f905fe2884a4889f8953719fc5174a918ebe4b6a540c2f905fe286c02b89f294fb1c1c1da4a7781c2585a53ac72721f524665568717872a0e6c2c58919123e21f438b965c94af13c48c34a4987360e6487d491f87360e642c5891f10f60c4c42949838f0e48e249ec39507360e6477a90fa923f0e6c1cc845b062e43ea488c577122110b6216842f236d24661cd83970a2249ac2c542cb83960b2a11ac23514ad244e9108498921752bc247954c920b1134016438da43a1eec3bd838d275123ce3b5885891d35b1c94e4235846a309225ec57d156908d611a84bd06ca066448c8545096e2a5c49888e9123e15f426887a11b1a1dac40888b5125a56dc9d488f30d7e283a11ac4bd09ba0664524857107361dac863865f06b21cfc11a88f2897b12f448548fb8b9600a41e1850091db0134444485187d24a742db800d0795153e1e58310897b153c2bf8765298612f40cc885091cf1d941f4944118992146482893d11be244c47684a31591153e47384bd0a9e23ec53b88511536128c78d8a7c90a3214447dca810a9d214626089308a9f0664496893106ce1c9c1cd839911be314453a8851106a153c1778137119a22fc3e387c3295e35fc9d4954d241a1ba415f825111f60a3c47693df11e5239e4c18a9118a651942bf85a329860664476826911cd24f61b183651279314e2a281991491313633f872a94932464524892c951716e42294983930614fc545895e87df0f241e3800d07dd260e394839b0732214c4c1881110b6231c6bf83950736313427287170bb931461cd8399297e29ba626c5450a7e2a2c54f4c258332237a564c0e11591305619583230499242e0cc890a897b066425e4acb8ed6169a25ec4bd11bd08d635f823495170d9c474496d8d9208d2474c39b072e21ae378886b28c1211e13d83071b9d05ce1db896d0d7e39acb84863f02e64b723bbc2f924691b9641a88c728c112f64748549072e0e6454587770ec2128425884bd1216244c42388ed06fe1b94126866f06b61264473965910852b261cb83992526064a545ca8b152306644984a8da41206b2545c8e90ed62a2c54684b1097a242a546c1990a9223a42b985a70aba2a2c394839b0732242c863865f06b23adc4798919278255d2545c8e915031ca453ec39b0732))) (q (ReplayFast.packedGroup 6 0x1c3253ad4df19e529ce108823a94c315047b64a5f85f6514252cc0730a61295e0a4802894a30f9421d4a4ba86e2c02524c4a514875ae4a1c4a3987ca14b24a7c94f21a128ce1ba95f4946317340e8825e945b1dd423b4a27839e491a09aceb3005604d4b638a5e9443043450dc14514331edc00546558cce19540164a15aab2240a509cd410de633ba506c34328ee5472502c4c30d4527fe9b686bb2a7127e61a3818893e717cca6649ed942e4c2a4f5c3a708cd278696b8d2e93971d9ca61477f8efe21524d2c54702e51f163dd92108a8748e43e292d6896312c42a18e6a841f1cc495940838106083a4d1c083154d223e041888e8b5b020c2d6478381061e0a005c08300151dce041877290ab020c42a488b8106222a3bfc0830efd1de60418778933710e430c8e2e932716847fe496f8b4a16848cf4969874a13924b1c6631d65257e337953692a3494443e4395860a0e524a4d21325290bce2e789a485273714092827303660bcc1494931894a127622392d701c219dc24e40a7814e2b7a3c3c81312050bae17582ac88271e1ca14440d894a19dcb5941ab90fa1eec90e8412814f029c5b9840d15562c340cd826b1685029e0d58931161a0844053840d0ece2d0c46d894386ca24f606b91ac92632d94486d18b25ad029e4868b0d081a06ac2c2819d0d0615841bf9257290e11dc3978353014e3d82486c585035610340ce824706a60de41c88b6501e20c240708b3326722aea0d5c1ab16862bdc2068269161a2aac0ce41ab921a2bdc20681ab16e65bd45ad8b65125b371448ad2691105243657b890d15ee24545ba491f8d7e0f8248ac40d16ca1d9c48f8b2108422d6c393834b0fb2485c96b8b0d15561a0c23b8b73125a0dac59987050dfe0e1c91c86a5122a22fa496cb65242e4b5c586819301ae236c1048321100a4c1c13983091665247e256840d96ee1034586846516c90b061b98729242e484c1608804872b0d4413d8ccb072924760df9413156510362068b7692330d0c3e0d41f0f825c4a46fc21106f648a497d8e41131a07442e7440d881a2d0c48e89191642237c5ba840d16860dcc1ad8661248602bc49d4919881a2d0c48c891d84da2bda48cc8df16ea0d642068b4306e61984921859f815e167a46fc40d16860d041b9891915ee084446f8b211c1e1d3c337891d24a251dc18e85dd2b72204248ec3730f8e204caa6838501ae0bc4130837b16652466206890d84da2d0a46fc34106e60d5c92888c70f8e204c3a69553070a1ba409b82ef05ee4f7c599440d881a2dd446f876d16420d1c1bb947b16660d54afa48df881a2dd440ac355081110361bb891d069e561c57b840d16421f6490b93ef072f554c1cb954c8fb31ee445a8413933224e2206c40d06160d441bb858b10f621f4b6595b8881b066c5b944098eda0c2cab440238616008a1cdc373279e324cb53439986523da21cbc0830d8e018491c8ee1117e0434090878d028a36f49a587b4872b1f1c4638d7f2aa61ba409b8424857f1d7c2714243815e4f3a11ac7b910f622d46de92f90b19020e041824307360e6411a895f072a29d44b44235810608d44a8834112c625bc121839b072e0e642c590fb123e21ec443831705de219440c85130a2204dc37482bf12920df482a95a712850e56041896312de1d7c121858b010608d44a8896312de4b6c4a48313921a221a11ac8df0107090c5248727046a24b4209881504862924189858b10fa1eec0c3811b062e592c09b888110621c9c11a8395072e247c177892d132629cc204808304061032204c24314921c9c11a88150626162c43e87bb030e046c18b964b026e247c1778189235a24b44c98a73015e035c4408831072a0e5c0be810b0a76128455b87d90e32102240ac24314921c9c11a8815123209b44d1491984862924189858b10fa1eec0c3811b046a1c9c554899b13fe21741cd839509ca1afc40a891f06ae281c17b8a26902b08d41218a490e4e29640cb892c8827065c52c4235846a104c29d8413046a090c52483130b1621f43dd81870236258c48c888710320c5c26885771e8e140c36c8a052b4e205248cc413046a090c524875f0a763d1a480c581063a0c8c3ad94f311d521b62c084d10aee1cb439f92710daa0c7419188eb29e21d6a40ac76d14c1104e121841306262922209c2430b1621f43dd81870236104c40a875f0486162c443881910fa21744b1839507362984556899b09ca281435f8359140e240c516481592c61d8c498441384860e5c524893d1e8e3c5420993f51cfe05e40bb8ecf03f6371a38bc35b11660f1cb2a85f30e8119362f983c6846b090c1ca839b120229242c5831310fa221c3dd885d1032061c08d823512321c5c3268a4b153e247cb8984e505de286c35f88148e2f090c52483130b1621f43dd818702360c5cb258137110e206442e887b10ca0e6c1cb886d0a221ba438b8a43142a247cad3837d05de41544f6471784860e541cd87171336139450689e10d7e0d6450349198486258c5308919157908d61218901149208d418b964b026e162c43d886512c60e6c1cb8763157a21b428886e9139508d61218235072e24f478a96d31e8d272e4b18aad145a266c2128a049203090c4e5890114962a0448f49019396090c436858b1492221c18b8313103224043ef8a0c9203272c121886d1492) (q (ReplayFast.packedGroup 6 0x4c1c33f8e2902be1974a2a929b116612843548e190bce17a4b818a169167163443d887d242e4874459893f25ae367458e4a4b84aa011447a87671295276652d89a91cb2292c23289d9165d396657f84651639391e5be8b272492277a71dc58d10f621f490b921d13be22cc49f87c514ca11943798b2e9297252c71ccb1315ca588471bcb1315ca03845b54ddf8de62c02626c87d1643487471c494b8b1621f490e88b3127e11945b49239163924fe588923915fd22ce568923915c5054e5ad894a808b2c840a9804504aa0d4c519830b0722198445988ef0aa2154c1af8ddf0b0a162c43d921713be24fca368d8d0cde15047814b2184aa0d4c022815306160e441938ddf146631342c5887d29be332c59b49d396fa3b1c4ef41539bbe09541a980451466054c47784eb2b2a274c19495c693a70e440bc815f15811f161b68e36808b09543b68ddf06a60e3c4e980450d2e31342c5887b10fa484c3e28b1128722da2022c9d304aa0e241c7804502ba2c841ee827b1b9b01c40eb4b2184aa377c3b68b20989b2df47248b70808b09543b6838f13a6442c1c48ddf14764ed420f81b9036e0114590c58b10f621f490b921d13be24fc590942729be2cda4efce3b1625274e12a876d02a7377c6498c4d06e6373459089d328da2bfc33b8b1c808b0d4c13d89df1e461bb40a9841120a9010e022804295bf2b7c57141719b4647a2021c04302e24dfa6efc2550ece0d4c9838e4702f238bc6ef4e539bb244640f58fce9bb308046ec4e4d96c62cbc2cb8b1c9c930d3c2094e478b024b6c31a4e43a24e3e8a71fd09903e2421271dcb6b25ae2b9271cd4590f8938de1b88b009b0b4a8c6c2823c9c6708140f591369c6308140fb9100945728ac03c95fb27e6379a515ca2b02be05e41a98a3300460ddc108853108524ad4718465794560ddc1088353263e17ec30b92b70cae008c51981792a46142429880191c6357cc9f5833a93db57ec4f680231bcd38a633d8e2888eb19ec016416f9c5e198c1a98a3302ee05bc0ae86a90d4a4bfc23a4e2f86a605d498348a38aea0f0428044759c4e14c20b7c66311460d4c51988b302ea05dc0ae816907224c1ca108531064e0ca471382410d4211d40b7805f2c2907660ec94730c221a821f3cfb901020f9c3134e2d82ba05a4a5b8aa69bff37fc29841bb9baa08fc0dd8e129c5726341a9829b072138a61bc88ea9c4f493c30992e69c4b49c43a0857729b92a8e1089315050a2a8c2b3833a954714d4297854115450bce0e782f3006e0cea711c1c50d1a08f2702c1d11c092d96108835316c928e61bb821106a60cec346898c8a3718fc28d42f385060744179415b8a82134429c812f0256056c51c8aa69483053c5204e21ac2a109270fc36b2c4920b6268882c9c331794ac04e1787c618342984e158aa24d42709c32f02321bb2708c5812579383e26b82cc9c1b16ec92a4e0b8d2e4bfc298860d0c4e16ec2f5870d047a08fc020832f25c20b8a704c2410d460854b9348a39146593c11f4e058e120ba26ffc4d70e1937f630c959c9bf7011c02185009bf301bc03994549beb0cbc10a82e71be31c04016497389ae25ca6f6c3e5010137764f285309bb74a44a0a82e8954b154c2a88ac1282a14b20a8c151154925ce38089729b0f48e45ff43d987b2140a0efc58103be49fcb034b65a4c2361c11e494b96ca08046ee46578e62195c4c641ef9bb607bc4a54de9a40214aa6f3c21106a65174930411782fe045a6f1c3711bc5379635385e10d11378e1c58dd69bc33e140f68f7c9bbf3ff40f591309bbb07a47da4ddb83de3eda6ecc1e91f7d375612085f10475374689481eb1fe5373e5948b410b2e2c5a6e6cb2516222da45b78ae3137255d24e3c911111a00b433f89c69b971a6ca6985ce853b15dc14e4dc98b02530a6e3c5531bc9370e09885388c9f08543274dbf8606116a6ddcb2b09522cb26dbcb61094a2daa6d9c6190c1a11026d7c6db155136b6268852b00fa4d326d4c36706c22f3a6d3c36106c631b26d2c57910913686a6b9574912f111c252849a83f30a540fc87248f3f1e7c44b864a8ba30be49e744e989d2174256dcad7094e2b6a6cec21d16d129f62c08a7c9b332f5caba8bae9b2b55d465f4d919a7655d46644d8ba7ea08fa68bcd172aea32ea6c3c04b2621360658b8b412b5e2d1a506c7c7242e20445064c9399262dc2543c0c9150d35461df843e99a3011c8654c93964e56bc5be4c8b969e2c64ad78b5298e30c749d64c5382fe545a628d36f02f931365688add2b5e2b8a553caa7018200a25bbcb0325ae2cfa5bad1250576455a4adc72f0422256a5b9c3652dd10bf617e82f716292d967e281eb22192d6e34e8fb896874cc466386c519812cce33d863c96432d8c2328b0a81ab02bc06a4b0d86ce21ec786888695ef2c442328b6895bf2b743668ad0958b2d642528b629583154c9ed4abd8c7a00b2334c27b05d9195e334865700592a9e553802895774bdc8fb4ab78d121a82208c7090e02104255ac6c509cd2ace03c8530956300049c8495d9fd60aa44ae917e955b55b49f184fe943b16d42b6498f931e2872554c3c12e052a9e37692d895474a44a0192568d7b135c35e4a9fa83e33aa54ac14f073910c619e84309513221c40c96e894af053452b4a818cc2490a2e4c33d14cd170622985c90b82) (ReplayFast.packedGroup 6 0x1bc44564e9d89ea519ca0e4e9b823650b255ac4c71569218e263886328511df60b3946080171df4005467386ce19cca3049eb888e128c4f5424d86b209323c1c8c710021d4412782c6899f1e0c2674e978c1a1a826cec7291b3a3632537c56f0a05237eae48a6e919f0d5c46f401d86ca1bcc17c9445291a035c46488cf04be200c40c81c9003a0b1a4e1c34f138514564f785149d2b25043dc4e9186ce4f3c05b80b30bba20a4408921724263a069ce8e809d1f1dd464d4985930a0fa2746d65525721aa2744c303246938ae2e392708dcb1ca426386e493ff272c4ff44c984220ddc1a9876d11de198427585591c565592142c6710cea123c264828508cd3a1eae095b69c771d7c71d4e8593723712741c7750eb93a06aa9954d1afe043406e86f3143528563798a149cff0d6c3a395512ac939e606b92c8930b261473bc6151ceb4a4412f4e71801a03d2737c10d0b5939b61778a6e9ccf1b1c17f87849ccb04dc25e4e63949a348a3bfc36107590e2e3af891107160f5e2db83d683831bfc3ba85c703810f5e33f87ae87ab0f541eb877e9cbb31eca1c8d209cb71eec4cc4867842e00a228ac8670a2939666e28c349c8f0d4c9834e3b92221a0ca618a2d0aa2196454e86a090134cd440487749c7308f4ac28746901317d42f3880886eb0f5c1ea83749c6b37ac6164e2f9b8a2bd24aac72f06fe3ba4108835711b651c4074891b046626244aa4c4789d623bc48882c30aa219fc6234791894a1e424ffc21106a60de439786830ece24842b0875713fe256a714c0e11a5d388e10b8aa69c2b54d49144e0b865e0c841574ded8e5a48a40bd85592531379e6e28aec982f371460b4de39b824e745cc4ddf8de25b8a6e6c7d906863c7c16082251271370e1b3836517e90e5e91c88b5242e0e5a6d7c57729f221b26d4c32124e1367626288529a270b0c1594c8b90fa220a5b2c2330f892b7e95d959104bd2ac690992172aa6275409b8f88954f0dec9804aa381722b32064c0c916d12a1e07480eb00512a063af8dc894ff2fe42108b8a94b70d9c6c441178e5a0dec108835b0f8a004c06180bd01d600a408b815094b3004c07c87c4846b0d3c11a49cb8b02272a525c6c7281928ee6cf940b0a0128e61b887292bb928ae2328b5693db0d3420949df8ece4b6a4eccb7d10c22bf24e9d2912d35271e32e8e34901308fc3f3c1070d5109be088826f10121f9a4d4c6171d8506f636d813303792566080912e8fe71fcc005494b9b8a2bca442c36b110924fe39389c8804317c401047dd807a1f72459c38f147520963af89c6854b0a94558442d882e10b2405c3651b511f161ad8a808f5b010c0534785868229fa32bc36510490a6e4c6829a82f70d5c0bd464586b619843a345fb86c60d945cf45c586c60d9c1b28baa8a3703848d643e78ebe24441f344db8686116a1f3c35907160b0c2a987410cb2171c4468e82875b0d0422d43ab875634842538d12875712a42528d148723371461c438b86b20b0c3a143899b8a310a1bacdbd127202dc05986410c8a1dfa179cd2b08ca3482142c3ad07561dfa10dccf310c230b20efc7ad001507061ac86d70e8106ee9d480b70222049c360816f8f0a133a0adc8c502a7499c44140c988422bca02fc451043501161a39336808709541a98043008a008c519805f1456195a02fc377042227b4a91800d142e379a022c25500860ddc1088353008a256433180c1131a08f4a97869100be0c2406485fb2616513c7dc40c984220bca02fc95904220ddca9786950192030452b83530cc608f44c6802300be4ad40e2956d0b763854551405f8d221a5434089590192030452b83530422198c11e898d00461db41bb85fb261e0714ab681530a1216ec70a833b087a4c549a781c11915011612a804300461db43b3837704220d4c02f815b0612053c1078e050b9e26345b2823d067617ecaf582db2ada0114268853b27b901160228c9282b70954021805f00460ddc108835302b64ad4afd880b06760a142dd85c30422388c734415b84aa010c02f802306ee08441a9931f0d1a28e4930823d0096054a022c0450b15054eafc952280bf023c28d9534808b21ec43e95b9243a2b7a021c25506a6011447a853b01e2056c1858131260e010c51983910b8a0c9c4e992cd1ca6057402f8dc302a626a452d8ccb118e52bc6bf838b1bbd054e2c68de310fa2c84588405f82de593c951805e8087095402288f506a6056c1859307026214ec0dd80431b86054c4d48a5b1b6e1f1459088c70f8e52bc6bf81930de6123c597415384aa011429d815b026206ec02192cd06a60c2c98384d10b1a054c43d921713be1f1453286e902ba2b0429884170a0106ee1858375029e0f7413d8dcd02f9010e12a804506a6056c18593071c7204c488580f10a7613443e292cd0086198c1f08daf09b650c455382ab071205341f3964f1c1614c43748e2714ca1284869404384aa0d4c0ad830b260e5a2c12a815b008a14ec966835306164c1c71c87c502a62994021815d012a1ba452c415b84aa0d4c5258a3301e2011447a88b30376391c71d84a113b2198ca9483b7150e38540ad93e3284106ee12a8353146603c4022853b09a216041bc8c47260e38bc0ef8e2902d6057c6f6865d0c4a0ef40dd85052ac6071a459ca4b04aa011429d88f509a20d4c4a58581188e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244449a8925063a19fc3ab860d0d3d099e2bb86588463099c54d857704da320c1bd82310cbe12e40d9846b0c86191c35588a9050226a407581cf04be096c33e8681064206b4a8546ab9f46197c2408eb31a62346c31090230d224da4813848b203d191e7d1865f015e08b42408eb31a62346c31090fd0d224da4881848b21d5190e6c9960288d715dc39f86a50daa1b3c2e642319d8a09b45ed826719061ca454d85771a4e34c422382311b26504ca05850724f6131469e8835118e5baa118cbdb060208c213ad6d51d9908c66938d31088e02e41bd8577046209d476789b084ef39dc94d4275888e06cc05c8a4f068a137481286470c8608944d883730e52484c429880528c235fc13b8275100e1bbc42a42319a4e111c0d983450c7e3b2476787b90fc61fd441b8d5b046211a4235811b0d56128c1d286bf1bde346a767d6d506e61ca4909885328c252bc2628d3d0cde14ec7658ecd81a6172c8514ecb81d2539a764d02b0d2e408c31082051a36024c7bd4ec78a7620b2762ca9b07ae09b46a24a3f863e28fa140c281025651a2753d2172a3d2a6e0cb8a9a90031fbc4008a5e9d4709cc7624e9dab6e3a1c40995b31a092a6e54d826d19892a6e1368a9b1a6d3a5e0a78f3d0902120c0d7856305da207c29a4e919e7a12040d787589cd735744b68d5e9c8b33c400e8cfe9ae3351400e8d628cb3197c25c89a887af1d7c48883d70cb126a606289a89ab73ab40c54cb5984e224c6304ab188ca34c2554c4b50a8e39aa54dc6c9024a55d492f94ac94b714ec147853093d30f0c23f49b9896a151c1db94da9353120424183c3089e00a2475c6d51551238608f8a1a8ccb19946d247f7803a069c3fb826b18e631a4b558ca1149a32941f38a1519551fde3fb834106b619841358cab18d20c1c18188e0907b338c2328cd88fef19843af891106fa070427184eb18d233642a89335088e1d6c3ba866f13d10b06a7e92cb0329069e143801d034e56fc16084e30aee1fdc14b89a918110a5e2718577050e13ac9fb835b0cc22f2c5fe829714521fec057883d047e090427a85f5065223ac60147f789d61afc27185770cc21fdc650859718e51fde19e89b91a0a359496b87c70f761fdcb53946b2b7926e62cb9575137234024f4c5e70d5212844d5480993d23a9a160c287034e56fc00e82c1101115663fb85590fdd202614395bf10120cf45e594a510223a9a4d4cbcb17fa52943fa829690131d7c6044559841226a2160c75f1c8a0cf41ad8661279e3a9c0578811102608fc12087bb0fee06c4104957510121ca416085591d2231ca404cd0f1aea56f42bb86bf0c89069e00e81a710120e2a4afc7751d8217d4a17480989c615442bb85530cc20d6c19e880912be0bfcadb8a5b102223840bc8d8c94b70a1c4498ca51d2a35c24afc26b195520262718577050e13ac9fb86611011069e00e81a7071709ac5d341a7856e0cf41ad866106ca0e2c39482ff279e3a9c4148657015e02cc05b8811023a090490b82092a9a201403081a70ef21ed4449814491c30d949e78ea7015e20441cc824087171d7c19e8cab05fe45a47534257864e0486197827f11c10076090838b04ae09b46188c2706822e4417c8a5b18ca257c00e4a5b95021d7c6308859149a317a4cbc39b1969095e14395bf04da30c44cb8c6517220cf4af6801d04ae25c24cbca81172221c46304967922211dca618551035104861c583411c7658244b38121132e309c5c88307060621224cbce3b2c120c0c6c445dd873a4ee4a4c86e903a21d44337826129ce086409482c3140d048639483411c7658241238a5b132e2e4444995b705fe195c40885dd10524f3c90b9213088e048408e8125016655346bf885300c21bac3f94a5b85fe38ecb048d8892cf38ec1368c649093259c1c2438b90920e2c6558c190606296a1c5c84904d231941c5846518b10ae63949213100a35fc37582b890931d7c4248a9b18e630645588c6910b20f9c6508ca5149a2e9a558cc73174e02e46e287b9242e37ac65288251452328254dc84904d230c45c8875f1536309c42c83e718be29346304a9b90e231844128c5f2aea1ee490b9592904b24443af882492931d7c1ac891124e21d042a882c31d2e1d52412cdaf104a23ac44686cf2cc525161e88440909324443af92db03820f5c32c884904d232946348e9d194121266138c6112da317a32cc9110ebe24940d686591d46171a1f3c75f15360f9a1c5c26917210706488875f07164cd438281c08f0f334caba8d5c8d0f4b5c6ad468592922ac22eec34106ce17749e786571052204405b810d242e223c0c94559868206940d38a1f0fde1e1a1ccc32f073108f61ad8211047a490c1bf872f1dd206e448386870d0a25142ac88489d8b0d1ca0d86c92acd3b06a0d946709e938e6043802894530a5c92f941a93530d6c71c4297824a0a5a3dec37d255e41544d4875c825304a40968028852f1b2414b4655826e4e3a107c21106fe0d6c00980f901d628a49218dd5041e19543de81d1124136be29d84d11b5d3ae617f96229d6b021c0be42eb83720baca88481b848a206ca2a478f911a1e3a758c2f91b11091629d82449d5b02e461f4ea985f22212753d51d070a0d8c5d34ea38eea43a24b6c4c712d9077e0ef81269d3f06940d388049ae335c4aba8cde86931b1c1a48abe915b) (ReplayFast.packedGroup 6 0xf161e28028840f120495883c1120907ce1038fab21fe07cc867438b863e4eda008c011001a0552103c20703ce07fc7de4207a26a079480141fb840e0e2c0fd81fd1ffd0e2e7e581ff22dd081e86e90fd040e3ea219fd6e11fd10b0602883ca85473fdc8f281f322590a660078e70836305ac0bc95d111c9069eae7917a827b030c70e411783ae0b8a009c72d002648a4075891a803b00741ad8661022e48fc04e9449097208549e9813d2d560b0c15193f50c463b4c30b80931f7104f600e8117013a198425c93d300a64f8c91f4117832e007408b8729027a5aac0d388f10f8a37b48fd80af0362349c69b8cf117b634c43798447053234f48858b65052e346c4f59507106d0a66263886929f906c600e81a706061f1405781b0852f021c25f854114a1069e0d3811719062ac4160428586520c1c0a7910b07ba37d40ea86ec834f15641c5413d803a198408b8729027a1f140578a592b7e069c2bb81b1198a33c45ed86f3068e0db4139833f1afd06c608b81ad86ce4f3a0d3c01d027a29643e280af050a069c5dd8bcb14522ff20d3c117132e3a7408b413d858204f400e8661044a08542bb8645035a045c1b985591906349c698844701c219dca1c884511961284251878b1a36127c04985470c46251209ec1a70ab2331469b81b1015e506c3dc9217027906c600e8559198a34dc09286c906020d1c330823f03620a643fd878d052d15663fb826b192d0cfe2ac88c6834f2f6c0d38bf0827b045caa6813d0fee1a1c64b4297852e1fdc3c341a7834e2eea160c38b17b50a5e69b9575198908962bb8e7e822f089408b8297032e351214bc01d0cc20d6c3af84eb09c615442bb94c3032e2f6c6788d311a6e320c07082c11a7a0f9c11880af050b33c469b95bf1d463312118c23f048217d41948712844b007408b81971a8a0f5c48881c10cc21d7c69b8cc509d6138c96d933512be34f208bc117003a0d6c11280c70cd6490c49a8c091a1e35b465582f906822022112c1171cbe0e0c00e82251812358c68787f705f2090c3e24225870600743af84eb09c61afc2a88577298608943fb8cff1aba29344ab8d5f07ce334a112c01d0ebe13ac4888661052e2eec161867f1291045e1a0801d06b6089411880c70cd648fc2bc9449097224d408b832f065208546048cab1ada3a5c0a788090e120bbc1734231803a045c1428a911ac508961a0801d06b60894063866b126a490c6048cab1ada0c0c4044225844a08c4142c3830fee0e2a118ca59003908966b183d7038239ac669413d9a620384641401d844a0d6400e89352dea04f461f8c65046230c450a8b90846304f400e822506b2542c32f84b90d7e24d4632955118be5bd461f83670462318462c8307029e2e441428465183104f609e822506b20074a8586d10dae1afc32f955109725bd41368bdb1a6e0dcc1188d3d1a62119464185cd0ca61a8c6d2860d0c222a5412f8e7919e10a161ac950b0da21b5c32f85cd1c0a194c6d24231898e518437288c7088a21744b4967a827b08941ac801d126a197cb7a8d450af2542c36886d709723024b04813d1a1e0be448193cf102202bc90b8483089a09a40c98da50462035c2e6969504bd04f61128359003a24d432f95511aea5bd46a2950b0d7e12e413d8307027a35ec885814f067e0314a4c8284867f5bd41ac89351a8a197c2bc8483089a09a46d28e05195504f6b048c090972131c181813c850b09a4655413da79e59dc0578813090221744b4401d827a313c0cb801d187d04f60cb813c84430d644eb8d12827b088419f8cf117b6190c6a286f31a4e1ca41b58a4f044a3ab46e287b90f7e1f0c90b9213107637ac0c8954d0ea234f409e8139053a34dc698844701b60a144e44643844a0d643af83e710b234f469b82c101ae34c40708c8308ee1a0c2eec9670c36097a19fc22117b6349c1128307038235141b9827b06b237143dc921724260644aa6813701ae3a9c641837b0bb90c6e5588d44844300745f882211c8a0be4ae1801d05f20d94112831b1ae221641f38d5d149a357a110c225003a0c1c0e08d7106060d94542833f070a4f3c41482210cae204405a80b10dd204dc90b92131d024f7c64b431b8ebe36246b14231974e32ac639875f07ce21646528a4d194108960cb8225046212e46138c3f05fe0cf45c8831b18ca3a1cadb8cb5044254dc61888111026053c374866f242e1eecaa6957501ae317c29d8c590a6211941478c1886371d7c4d0846b0d7e317c4ab896d18624b6c6304231987e00746274225832e08945dd8225198a2a6c11884b908d6338c18d95bf2b890c6e1128a9b198a08c425c846b107a31a4671834b0606195c4b88137039e0a041334231998a00746694225832e08c4adf8a9b04da2f6c678836b04e6089432f84b908d63514379874d2632232469e88030a7613442df82c711d607241868643028606cc96890e0844b08c41368cf104e62f6c54d95bf068a15dc69380b90c8e0c340d9831b0cb235c437986ab0e1e14ec2688a3b21ba089498d46aba1c21b9c81e46598aee1d7c6d486aa86370c3454d8d27017233c41b595bf0c7e529c730831b04121964355c82511b6303469e46599ae21bcc1b58dc50f72485c90987ff2a7d191e54d826d04622f6cadf8c8319e209cc1b588711a7a20946b886f314721e0a235c65f0ebe)) (q (ReplayFast.packedGroup 6 0x34a451a893c92bf01e4a2a493d869e46b44af964a85e7006c4c881bb05e60e66393836f235a592c2c5887d0f760d3c72482d312890bce179893d0732162c43d921725ae34ca1ccc66107ce0dbc8d680e11a5a162c43e87bb10f6484c90b836f235a038406c8357147a34d454f89af060e0e6474089bf048124f61b791ad0b16038443e87bb07210bce69483e705e5223e57689ed168106ee4c8826b03751e661d682ef111d1c761348b888377006c5e989910e3a2f744e284dd17ba0d3c3938bd5088e220c11a885310fa1eec90e81890376061a38ecbd307ce2f7c373ca4917a9006e00d86e713221e6438e893d06de46b426d826901c20bbc4478c56927b0dbc28d8d688e3b029c25c86d906b224d41b78285018e1c74049893d02151e6600d86e713220dbc71491ac8f1f09a4579420796d211945be413d88ca345200dc01b0dce26442c28207027a1dc43cc878e8fef03845b4479986ae1eb425c866328921fdcb8b413d93221b9c00d82070b02442c3c783570f5a198ca2480c70c9e04f44e386ed097222340a68a61269e1c723c7c43309a215d429d96170b16038443e82691386316a219d6170b1609a4070887d18b6395c62a42078db20f9cb0b80d7040e12e414280c712e21c72142c2692c2e03841b7879918b9081e021843280371b9c4c882070f1e0a1426e853b1452006c52842858b0a1dc48858a290972284c1ab86632892031c09e871d0dda5c5c4e382851c4e2982509c75d14721194b5784131a8d1e3e1b786d90eba162c8d6964b10f621f406e80e1026e484c3dd8a3d1a6a507c6bf8a9f0dd20c1c4a49055142630e23aecd2d08ca34ea103c6e713220f9c2c08a3b14f21eb433180c70c9e284c25c89c7111a1d7433f82070da61e3a53cc4dd14a30dbc8d6858b2c96038443e8d33147a1eecb57894494770f9c51d83570f5a198ca2480c70c9e04f425c89c70e3a22348858a610dd928ee4868a399a6634b44f68c3894530dbc8d680e1167d284e194831d28921eb2373c6e713211c7640487ac8dcf1b9c1358bd88dcf1b9c38e49cf8d12182c354471d8e3a2f744e284d10a7615d44e4c9c3202527161a7841317ad1c7638e86e786c61b9a38ec3e717be1c741f38bdf0cee2f5232ac8b5117e485c3c681910caa1dea4d7c0b7024606124c8c991032e020c6338969172d23861a083650b161234b0b845b2c9621f406f80db05f21eec4708188932f01844a4499181062bfa447c357189a162a246c36510f621f490b87bb2416064c90696a70246047c44740839322065c0418991091a162c43e830b06a22c82246c08313222b9c246830b06a20d34393858b10fa1eec90e8ccb03121ce4138827b044e2c041b587ee80371344885813106ae12e4a24809d0cc615d494383e1042606dc4d4801b14ae3ad24c8c083132226bc4cb49b1a4665c4a4d7c08306ca0c0c26d4997936a020c4c8858b10fa1eec90e834f03124ea4a1386bf18fe265c1ab96f918d60dacb2589452359265e49c822d182126465cd89910b160d0c43e89970f7648741ab81892bca08b45bf4997868621f4443921d10324afcb8986bf2df22e624c8c34308262e8a4b8c0930215257ea6b894580c239bc0c34083810612344a28197162125160cb88d90eda5bd44af858b10fa1eec43d9213242e0d444a2897114661eb46f596eb18ed25c658996eb12e1257e2c5887b242e07041f39634928b162c43e87bb10f6485c285804316260dcca6f8a7b2a9a554c3748061026e109463789af1292303a246c197159d020e041894512be32146538365091a1bbc656448d86ca273c2c596172c9621ec43e813700c204ec0a088650f7631d413d830706fa0b9c64f80db16221234263920d2d4e077e01a81de891b1ba4288848d092e124c1e98835191e12fc79a87531e51257e4b4895e92e3305c64a495f9902038c90b92131bd65bac63581c1190d25165cd8ba9174a25142c586ef110e2eac40c81c112062e624a2c3610b8a07045cc40838a1625144af8c8506ca0d041d6858b2c2e592c17c887b10fa018463a87bb108e4834b538cad021a00d404c946d01060ae24afc95f12d30d94373495f87ce0a741ac910b0a1626d463f8c870b160dcca6f91ad2c9621ec43e8c6b00c21eec41c830707322c0c4a48c110cc25124120920f18f647ec057823318fa0a5c4f58c7892930d2cb6d80b111c3061c01a88e0928b2e6c5d483e711f7171437348eb80be00b2319c307029e1c24174861d0a61020e319808291931254a6348af86b2431a455c8af0e4522a62e1957090d30f4c8d5405585620154278933e90bb1d7c42c48558356162a099c13321f10cc62bd8330908b1bc4509483d8dea2ce2283cb752169086e10d8ce8805715d401583b71d66158c74d8506906f48743dd834f1b7a1dec39c80af023618fc4c84173896605ca3c1c2f90f05202606386632d3e027236cc3590db1201e4e289028fef1aa410a860b0d111fd625a81728db31b64a8547e38f7648744cc95e48f0f1bc435847838dea22aa389c269184510ce1c1858b04d25a0443d843315e51bbe3788a7a8dcf0c0c1d646d58972031c3318a7901391b2638286ff070e081a355c36f28bd1a1e39387d901ca56849e7466b8aea23ea32ccde103d6081481646478c9202e499988608c8712e4b0245f5828e56aa2acc63f1351) (q (ReplayFast.packedGroup 6 0x554c4ea86e913a50ab61a8830b26f10a964a2955283bb162c43e8727069e104c169893c82ab2e347248b92827301ec1ac840904a901ee0ee807b050e055426e8131054a162c43e87bb05e60d44185954704f60ab44948afb166e2924b5d836b016202d4b2591ad0272268ca4e42ad850e04c41a8830b2a8e09ec2c5887d243a13741568aeb11c60cc61b5893c85e7162c43e921d0f7613741438b4711fa256c9d4893d0d7e0dac41b830716510a965718acd15aa10841858ad92026089e90e88370d7e4ea20aac1dd00f6223c1a8830b06ee28a42c5887d110e1eec0aa8afb2d76046caa3832f04f60a9459b41558f762924057921d0e4e0d3c665877b127209c413d811b0c7e055419889b3044e0bcc406848106d612841c74331a84e2bd2156d6dd0d7e05dc75742a586d646b406b932484fb2f5c4f68b8483bb09f418181dc84fb0e0cb32407b80f60c2c12a41ef86d60504b2541dd86ca584422d41d384be0ebc35341c38a120774308844080f701ec2c292a5282e06720aacd9f13e60ac203dc25506ee0ab42c292a5081e074cab4807b026204b40ab815509e63ee45ad86910966097ca8d8ab30385055620781d30e1e029c0f785092d1e05549e5862883df3ee49e581ee83870ddc094925d042e0a94459869126e901ee952956906ee05f403d814d221609f475786db0da617340e1952710ce097c4ed8219139214246a88a0483870ddcafd80ef2a5a070c10b89d726d622ca13ec27d1f721a44198953304bd13ce28485312a3653642dd8e7c896709741978a9b2a1e1a8a19dc5091746077213ec33b03ba0cbc340833080f70044a96832704fa01ea156c2550b0a4a94ab484b30262055c20f839d06720cdc15689e5276912ce13d943b06f6074c50390f902fa5444a968d9f006e053cafd92f509661b4c51881bc896758c4942968f0d3a10ec313441f84f650ec101812882ab07dc5ba407b80220554a96962f00f64e1a207c585254a4de412a438f8a3a2cc219dd52d09660aba14fd6890c4d080e0c08e2283a731dc2c2816102da4a9464f82552ad21db40e9853b0a8e13cc053870f130a4c3414f832f1c1654b435f95fb13b6162c43d887d242e080c56d8ccb1bd62cda101c8811062161cb6088b7040640142078f9c853f1614952956906ee0a7caa1869126d6189a14fc0650b0a4a94ab4837711663ee420f833b053e0e3c340869503ba5b1c458858b10f621f490b92130f7631bcb39895d1bd62caa1c7ce6918ea09820e9c585254a0954ab4876d06ee05840b68c9f18ee074c2a0838f2a861a4431383312c62382a1c7c585254a0ddcab4876d11663ee46cf838f065e382ca9684b3ac6200340ee438f86621a0434a868d03ba5b1c240858b145221ec43e95b916c248744ec43319cd209842db96312bf622520e9c2550b0a4a94ab4816102da327c63b854b0b06074c348862313ae54b400695fb03ba097a0e9d2a52ad21db41bb838f1f724ed420f84b30d2a074c19782170432382ca8884530d6d074e19d8e6904c20cc40e99264993f0dec13d839d28764c9c0e88a0721f2544435a8001192b00dc49744f389e213ca63bc58518ed223e4478b4684370dac10d4c778b32067263ad5fb27ad28163368a0498df36dc6e08dba98d715442814c678a8202440be4c5d9a5637046744c5b9c5e2d621c4c3891a55315e2c584c726e1315634e968e989b09b4578495b9bce2cf2090c72f06fe3ba41ab80c7024254d44ad412186ae084406380bf131209046ea81210051305ea368a7b235a567cb254c0f8d0615d42c092bb0dfa1c0c1c38e01111a1b6c1e0927a8cd307443344c0dad7630b20c2d4d703092eae7d181f71fe502fe10b80e9089e02fc056412181d604825d2c509261e2e8e30d8530954f03f40819325261e2654b188e8a94d3031424046658b6e16e43324a2994522b8a48bc91714d10ab613d8aa700020ab2279cd9f09e60ac25ccd56f10f92e5e1fe91b696eb3fec7cd850f1fc1203e2a9880e964338c46d84ab19c664f1254dc32f06422a46b448e7a90cf219ca914a85a16a143c8d549db86a21a44a11825f065e086430896890059161e2c38b52837b555c0de89da94f307449a04a499b7a5b6c57d438f871e3ee445985091b3e10f2515cdff0a591b5e25c83590cbe542c36b86d10b9a194c12f86a30c220b0a4c4c21106ae26224e4c4d12a95258e33f8626923f1d8c42c47f7a9622512103cddf17bd032606389628037032400d8197014d032600d8207032e26443fb891f00861e44064491f80861fdc1f3842586de247c4d9964b2dc6537c09b86e9084a2baa48fc9b315f91fde22a81970086162c43e87bb2ce5081e00d81971322247c00d84ad040e28ac5b04207adea1fdc26885750a76272410347f7adea0dbc8d680e10fee39245b14a3b928a064248fc91f003528d60468e38923f065c48f4a139816537c5e6491f95b2284c0218acd0b160d3443e8413243a2b74b6e84d10a7604c448f4a29959a27b456e4a13adea2b8a0ddc4a71485006e4c8826b0376264400d8bd90f2234ba00dc1bb003626441358d24937f26fc69941bb837627161358990935f341c50a8d7692e3162c43d89412d010bce5af841316b106ee00d82f3037626444b88991135e1e4426e836f147a24f24dfc421187126be3c8829d1a6525c614e84dd06de) (ReplayFast.packedGroup 6 0x504134819719d50cc6143807b0106080c00d850b05ca07040cb828508910b96143807b0036020c1b7964b028246b40708c2e8407080c5148203050e01ec00d808306de0b9413d83070662162cb25887d026e1eecb5d82690236223c1a88e208663162c43e8af529762bea172c36f0b16592c43e8141243a2cdca138b3084070a1c03d801b0106080c0e082e51bbe2b92172c20303820a1c03d808312e20a1c03d80830036080c0e0836f2dea10943778b6084070d64143807b0036080c2c5887b10fa484c3dd8de315ca24d4b394203850e01ec041801b03570dbc8d6964b01c20504597413981c22cba056c58b10fa5964596407b80f609b4172407b84060b941a0807b027206ac5c989330e4e5bfc5ca8b8b03a609ec18380ad171e162c43d887d24ee1eec90e8ccb044e1cdc1908b890d82111c87d88db099a035c1ba8896840706ac172807b00ae080c0e942e5835604e40cb8b8506960ebc5ee813f0b150a7602b8b851706247ca6f8b94835725a403d8139032e06ac02b96af053a0b942c5807b00ae04e40cb96af027d0b960cb805706f60c1c13d858b10f621f4ac487bb1a8e06246e280af1a5212e436483b5261a0b9479e81d1070d0a7603d81ab00ae04e40cb96af015a0c1c13d8131188230f4224858b10f621f461c92770f764874665873706421afc46d88371d5e035c61b85471cb2086e1e98896835704e40cb807b0436107c14e84f30b1606ac20f429d832e1b6442e858b10f621f490987bb1b8a3174692421b82720a1c0cb807b026214ec268829d066215e421084e10436162a246c8b5117e485c3c6848c84375abc26e821b10f515e614e853b032e04c42c5887b10fa1a143dd8d471b8a303c694433189ba30b44c083311881086e43e821b0a271eec24444f39a7e07bc67944e186e60dac67a8c0f19d112ce90b87d8843721ec43e9217243a270c0c88575043512461b2848901c503f60c9819100c2043409387a90ee628240a08a46815b442c29d813104f60c1c1bd943b029e2a547028eaf02fa1c0436d8103011a03f4493802d0052098431d80ac891b0644244d2170e4e064c74f8944883f30b40f78c3c8813484ca0f8aea834b2f346058dc1180905560f78cf4810b2a7c69a407b80f602140aa81a5172a205418bc1c1170a074e5c1961b0efd0696042815500f620545c2836729be1bbc5c1841f171d0556042807b102a0d642c5887b242e0554341875f150207044b384770c1a186c0e9831682ab162c443881910fa1eec43d9217050e20541ac840908920d941a0961724164834b5396770626018409b811b021a00d404c82ef034a05543778c328893310c61e843786e61bba204c58b110e206443e87bb10f6485c14388150a16107ca2b83650682585c905920d2d4e59dc1898061021a00d404c81a5828a1ed43bc81a50572269a042c08500f60ebc101c409040610dc20f858b10fa1eec6e28dc317ea1bbc5f7441f86b20c1c396841f140e1b4413d951121f250ec1bd814f1c0a325221bc34b086e162c43e87bb1b8a1f045e2443790162f3c7588bf4840710241ac872d0cbe1994a8586d10b9a194c161858b086e21f413d830706f650ec20f820321f207443dd82e508965b6c37492ab015e1ac424084b915c910de40a880b2c3e0eb2204c34b06b224d40e0858b10fa221c3dd88191b8a5c4c5e243af902a0ebc5ef858b15aa21f43dd8dc517a6197c25c8409081f537c5e0440986b21cb413d830706f650ec20f8a0721f254443688037125e17340e882e50c1a1a8a1d7c81506b224d4169c9b317a50216136808484431ca41b2834b0b16585ca36964b10f621f458680610f760b4c4a488c90919055613d837b140e0e7453c82e281631a0c3af85dd2de1021603d8085102a02c469d837314f6592ca6f86e9026e0e74676408582aa01ec0588373102a162c53d964b10f61ba409b9213073a2114285941f0109055603d80b1102a0d642c58b4910fa1eecb6d96bb07120554057811b0cbe199425c85792a16035c24084830d7e1b448d683a51b3e11342e6836b18ae088467a8d410e122a520aacb490dae0e22058c359126a2a040e082ad0b1621f43dd8dc519d2398c69240858b1621f43dd834b235a592c03089490162297203dc07b02aa0a1c123807b010a06341a78409032e0eba204c41315e90ebe2098c3a862f38d461e418d86ca0d3c393858b2c2e592c43e87bb243a0b4c0c38189128a1cdc39c848d024602642ec84e1134627bc4488449088e192a042c07b15f6065c62083652d5e36fa03dc85500f62b8c0cb826d17b901ee2c5887d243a1eec1a5808500f5002e2c5887d10f6592c8d682d3100a0184005413f90fa1eec90e808593321ce203dc08500f502c639482d2810b065c1368d39032e162c43e87bb10f6484c90b8a55010a351c1b994df2aa65534a308996810b065c2c5887d0f76371469484b914aa5aec08f811b2db602c405a887b10ca0dfc3418d33075e09ec70883071a7e131c2048317298e0634b338137027e4f7c17187790dd21bfc30d87950a220e1c1e9848909221a8c68e80851fde10dc8e7418d831a124c2894409860e09ecb2591ad026e035c9ef88db064258521d7c68306fe065c2c5887d0f76371469484b92db602bc679836b235a035c085825f02ea2a9a1c7d33d288a1fdc6bf42f39afe)))) (q (q (ReplayFast.packedGroup 6 0x1ba414791aa888b347c2538d348453002c2c6887d0f765b6c057822909c1109625c80930a8e0edc4be85750cbe2a345544289820a12e4069800b175e2e145ef8bd505122f744d2923917a222fc42b858885132f5425c865f01e62f642c5887b10fa484c3dd874b2db619bc057825f0d4612049c0810a81e7197c29d85bf17a21624253887d1cb64732069c0f301a6111414483650b921092144c5a90c52312417892d7188a1f1c04984bf051118a613485a986ca16a2222c0d3088a002c248836304d22e045c58a89110512465bf892d1741111607980d30661109600589910f221c4a198c71d173d081e5bf8b95081a2e2a08ccc891a9a11946a440d381e60414005820701620114341825f06fe539c08c80930a8e12fc08596d501a60134a6d8a450385046626e80b1066211141b2868306fe539c212858d094204643dd88132dd111161b2800b088a12442c6888309523332248c00b10f621f490b87bb241637142488c28888b33544f3893c8663002c314821d14fe220c43e87bb243a371491c8b92843b2f845f985dd04390ae6b5387bb102621f411182b9110656dc5fd42b99b865ba2111cbb311062ed2103c0f3040e0cc4005844506820d94b0b858b075a592c43d887d00c21eecb538dc50446335c37782b88bbb12a42ee462997022ecc2108bbc840f002c2c5887d110e1eec40c8583040e17622eec4a717d91766adb8b94840f1eecb53920d1b8a081c5fa4583970237145d940f38b06586419880f28b5b235c64740f39322002cb0b826901e512d604983b70a8e12d4450843a8b0f161c1e984a702f2452a2d4c5c9132110ce00584331701160e25c8105017e160a2c3c4a710d1160ea6b8119a41a5a9c08d80af0216021c046815d00520a0426a8119064e0cbca9144b5812612d41db843b0e5e13442c085390af20f9409582278302089a2bcc093076e12d429c843b07ca172a144c7bb051113867d193890215102e2a38c2485e30dbc07084a72c490a76441890b1a550a1665e8883197d08864f08c80820b0a74110800b0b1621f43dd921d020a330461d8347050a190c0d989990e7243cc32f8d38820b0a742c5887d0f76002c178829d0b1621f43dd800b2aea3074b6d80af001612e4321829d183a162c43e87bb0442042c08280931a2e129c65f43178016102a178c285062d0a7614e826d06620bc2266ca0d25ad0bc600582f1185613344c884651845133600582f1088b30ac1a0836500160eb42c582ef10f62c34ac48c1a85e3002c17880f32c2d04ee1a08273027510ce1348990884b0d9454442e5812627ecb6d422180160b9411083758b1621f43dd837488172ebc1cfcda117ad0dd61428c3b062f55d460e42859b8a5aec691812519790886172829d06ca162c44388192dd2585c0058221050a03cc178c00b048e02c40c68c28850b0d042c5887d243a1eec1348dc51332264439c80b119a908862c5887d0f76585c1b2964b00c221ec0058341075a061c0c48285021a00d41cf8099044225dc6108c2b18461de439486b1088e1ed4a638a8e844337141108cd6853b0dd414e40b191b60c8405842e580160bc425c858b10fa1eec1728316875f197c3af86830d490dd61368da117190bc625c82f086630d942e442f185e2162a172c2e513f10c5e60e82e52db50bc643e87bb2d4e0b96057817702150a76005826d17010a264fd96a684fb1c141c342719ece4a1a113c5750ada113c335420b84da2cf2103c3450e520d9c14485a8826b151c09a41df888e292a09dc2f10d0d03f60058ae9163a2c6c3c98b2481bb129453240d9a80e0ac203dc85d07ce152a02cc9270c7900ae43e87bb04d259ba005c0fd050e01ec06e80d9001604c426e801b0106162c43e88810f764874418826902762f744a6966d0e4e0d3449c96dd03122f4c56a863f0d7e02bc01584b92a922f445ea92b1074a0f4c25384450816210487d8059099a16b209dc19701ba03642c5887d0f760c2c0058ae3044e59ca07ec07b01ba03645c9858b10fa48749d486bf01fa58645c240fd81b20a1c03d801b0b16020c43d87ff001604c41a8830b0fca0abc5c182710dea297a06ec0dd00160a1c02b80d900f6006c041858b10f6484c6f1820704d221745ef40dd8016015c06c81d305390366143807b0036162c43e87bb01060dbcb25813b10f646b406e80d9041603f400584dd04fa0dbc14396af0912061c0c4899f03bd09f61348a508417065c143807b0036162c43e921d01060dbc8d680e106a2002c07e84dd04165be435f827d2dba2da213ecafb11c624f2105c36f2c96050459b88f7127903f6143800b040e015c03d808306de137400d850b235a162cb2580d910f621f40a092170f76082c1348c0d2db602d407e420b8016015c172420791b2002a101caf304d22cfa005c28700f6020c005858b10fa4874101820704d2082c13e8bdc840f2e4ca138b8c84070a1c03d801b0016162c43e87bb0406020c1ac83171b8a09a41058207126a2f4a18bc28700f6006c2c5887b2426020c9ce8b95032e0c5a005c00b050e01ec041836f235a038410584331471082e0cb820280170dd415b833106960a1c03d808304160dbc101801b235a162cb2580e101b221f409d87bb2db609a405a8197038234d43948a7b0dee002a1bac331050e01ec041836f0406006c8d6964b01c2) (q (ReplayFast.packedGroup 6 0xb4e03b81c2850b2e642c54275ab72038a133c5ed0dbd05560aa8d408453002c574410593062b8a079c363175102d65f984a517f102c64c18b4680eb18c433c87f1113d01164c18bb68007011405a800b000616fc13a887d050a220c4c18d28800702c405a804505a601d400180d7104a0f5c20f91ad0b160dac43e965919d102c605a804505a6000c06b9697071101d602280b500160dd2022c585033a03cc05a80030972041403a82290016000c05a80f3020a01d402284b901ae03a407585cb062e02c44c182668663228c99583e084cf099c0058003016a03cc08280751a66035c25c804501d60c5c68e91ad06d633cc53e8d3f253a0c042c343178aea32fc66389a51976129c2c4962510fa0dac90e8caf0e72034c2ac4267800602d407980d704ce051c8d642678016000c05a80f3020a01d402284b901ae03acb4b85751a8e269422283170b1a034c43e8f57135101d625c80d7084a11ac198826701d601d403c828f0442511429d85d48663034cb4b8317888a387c67a42819992537c657410581e602d40018105016a0a044c182899b4234e2140c0b50016307442a8cc6840f351c69d95af1991041606b800b040e04140a381930f8e1eec6c8813b08ca36543ae42078972002cb4b83af040e08be6d08d3a840f5a5c66440f3816a000c0058baf170a2b545ea8317068e12e40798bdd134a2f44253858d10fa1eec90e96db0e72278c057863f12f503ce25c8bd5020a10945ef828917a203ac253826701e626140698bd90e1e22b20e9cbaf17ae56bc5ee414786e60dbc643413b932255d463f40b18a7202c2082c4b908d604ea05ac585033a000c4a180b5020a10cc0a38b8916fe0d8c1038da11cce2e345c983d703a5051e05a8105066209a42484105828e09b45c48b8b1106221c40c8431020a2e0c71d822e828f002c2c19269044504ee25c865f0ebe244449a89a1063a537407c8e90816b586425c8003001603a407581470d0602d409d8b81045f260c5c9413b89721a0c05a822f0502204c40b87bb243a215c90696a72aea046c0578d870722102c1b0813b17f216245f4428189721a0c05a822f08620a0480983918aea1eec90e96a7015e0e4436480d3076a00a42ae89e8872348e45e64281a0261eecaba87e317fd08be1a0800b176a2ef42098bb7134a2ec4253858910fa1eec90e96a72bca02bc31f822f12f5051e005826d17022e2c0828813102e1eec42b920d2d4e55d42c6811b015e2e34253840b170d041600585d91701034e0a38280816b197c3af86a48163024c4dc40038b0a000c0ce402b8f721eec2709358800700ac00180d3020a02d405884cf0b7e12d41c88c36899f002c41283d7083e12d465f8d2f10e233aa25ac58b10f621f490b87bb25ae371463d4449997a1e444c843918f223042172cd290f223212058c0b50006034c00580b1008a16fc172887d04eb487413a8c1d24723102172c2850b1a220c25083ab1a52024c91c810b117e02bc60f42758f7648746e28cbd247234a205ac02b0006034c08284b908d602d4114c00b045232fc4c18d328453137411489a5121a3212114c13f0452312c2a18c78845329444c8413f9a6632141788d1c816b041400184b908d6034c005868304be12d405a8c1d187231046258c34816b041400184b90d06097c25a846b01a602d44c180d309720414001846b0d06097c25a80b50016011465f8cbb027e162205acd3308923472015c0d3170a000c0828bd5045200ac25c846b17ba269405a422997aa2e1434180b104be2f742108bd3097212d405ac229094e2f42001c0d3000602d41c4802b0b5209d463e8d211d2a0e4213ac465125a31ea015cb8517362f4c5ea802b110502d62bc800301a6041426e800b07121ca41b98275016a260461b8c1d1106129422383470dde21ec43e962514ca214c90b87bb01be036c3759553030e045426742758af2034c001838906e6041469083910f721eec377921310fa34bca5780850b1a14ec2688d8d0cde0dec25083ab29ce024c085855104e902d61a583730e520b942c6962514ca375c43d887d01be036c24a92171d3e1eeca7595532db61abc2868115016a1fca2dfc9bf1a410b9625084e107561ee41724389871234ac48a8d348af3000c06982d385a62e12001c0d3020a000c14484b90af226942128d33190a11946a345798972161414782210a7613442d4834b027a15e431f865f0ee216fc5298d328b7f129c8ea413d827a31e22d4cc1108ca30e22bcc58b10f621f46c687bb11723cf2224c4a70451088614783730b1621ec90b921328c20882147cc871a3e0bc469a42898aea2f7c5cd83710dde2f6429d84d117aa50e40dd88c717a2270c2df8bdc8007034c08280bf0512000c6218c3906e6112429d8579186a129c9468a7b28ae04dc3748f8b182d000e25c800b051e08a400185a9134a34cc6a3858b09c221ea2d4c44506e616a451e8d330dde0e5ea1b83968b53129c2708d1d116a48e2001c4b90cbe1094222837300061bbca3694df2c9629ec697866f19d604dc3748a5a80070dcc1a58575094e1bbc68c853b09a213843dc96db030e02bc08d93a50216120c79e83e102ba1134a6780030a59138690b921312150a3e05f84dd13ba332465f83730dde330c29d85791976129c49e928d28da537c53d91ad198e04dc3378497195e) (ReplayFast.packedGroup 6 0x26441cc8cc6851f48e409f42218b16221c40c83412a3a0d9417f899103ba0bc466d413d827a2f744c18bae827b04f425485fb1766399c5f9413d8b1e2714079c887103221f490e923901e65ba209dc35b0cc21d7c15f84eb07ae389496d855104621c5c2a583e9020e429208ec1dd1a05038e0cb80e28233494464540e38276046412380ad023a038c68f8beb1ab2235c0c640e381c6537c09e41bb869e0e3a09eccfb2dfe339a071c003027a3d74071411d8276000c08c82110f8a296411c80af023a347c5f58cfd06ca174208ecc13023a06ec50a86f3075629920ddcce719ee00acb53411d97a22ae45e14119832e04ec08e81191a3e2fac6ac85c511ae077209ecbd12dfe2fa208cc585023a1dc409d80030232198c06384b9069606ec22692b0823b04ec08e8d1f17d6324453b8d54823b04ec00186610232027425c834b27a61b64ab64119a4b6088409e81190dde006c08e89911262333208eca150dde0d0439482ff2b6e4f3c41486572c46204405980b7023a01849bb8e9f143108865e88be3173a10345f0413b832e000c09d8285000604ec2c5887b10fa484c3dd88390442000c2c5828f110e206443e87bb00ca02b4219844508d633247a58d4688d7091cb538903031a02bc6888e1519c911166058f4b177d10ce001858b051e21ec9099217048e537c2198f5d13aa0dccb75929103ba29d45128d0b11c226bc29d862c8867162c43d921310fa000c2ee843317ba3d2c5d74433a91e5c34b7f8c050dd22ef454a8a12851f221c40c887d243a21ec91c828f1a8e2dcc605428f800656dc2228f5d17b9088633087c514b202bc4fc96a705020214aa8822129be34ac4f58d3a844333b44f58ce8837712e433182208277065c09d8991037610cc135828e886709ac5ef41bb8b1621ec909899103764e7400d8941176908864e797168277000c14386d50276065c2c5887d110e487440c9239044204fc5ee413b800619840cb813b0b1621ec443921310320884219413b80060d1c254858d10fa1eec0c480af016e02cc11f92a30b1a221c40c813b04420a3c5ef42218b8a5ba209dc3470b1a21f43dd81870236221c40c887b2426485cadb813b14862f5451e8e8082772e6c09d8ec704411116adb8a7488673974695442586c6399a20fc35b0cc224443af82bf0e821a9435485510bce19fc161802d2aca1ad4194875888170d6c330875f0e821aa435285e712c5035625288832c4a21f406b883901aa042a14bc29716c91026183817a844b198411242858cc6027414280c727a90ede37a88ab1105095e1e89686847b1cbc1bf82291dd208f4543863f0cce095c0479226844f089c33543af8aea26a21c8c34d0c8d0dd61bd94c081fb157407e434b8972202218bc75f12cd0a1636a864284e31d7c623414786ca051a114c0c3131105ce4c88c68815b087c056401b850e006a041c287010504969218e0881fb15542744003801602b4001831701fa2bec5749239117e1e3442b8883129503f6056831701fa2bc2001c00306aa04942bb81730ec649c446886cf06f2002c11485c70cfe188c3ab861b2bd2245a114c31700060d54092857702e61d8c93888d10d9e0de407e85850986171c33f87570c1a1a9a0b9c17300060d5405680fd062e2bf43b68af315e211944418ae710f61024184956882e7000c07e80ad17122e2c441887d0f76065cb3941358a8e0edcb7289f9023602bc1c88e1b0bda09c207ec58b10fa487418b80ad01fa2bec91c822881fb5bd400140ad862e04d405680fd130626cc5af40ad824a05cc18b8135000615dc3b694b50c7e02b41aa800b014e23fc142834b13662d5a1a5cdd308ca2c6c58383772bda28cc596428596c2374c5b540ad8b1607bc4d9887b015a484c1eb96eb16c104d61a5800b024a0dd400196f5062e04d432d839102360a121c8c5471c3654ec26986de86eb0494001800b062e0dd458c839113062d4a1c8c76d2dea15dca5a8b4b0c7e374c5a6437582e60c5c092800300160dd41c8876708420d2c142858b023621f43dd921d2db648e4b6e8739015e2c6c58e81dd0d7e18fc178836b2a92264458a83c11c0228b21c8c983164e0dcc0ee437582e60d2c18b81250006002c1ba8b250c420c04142858b023621fc3c487230dd20e445be876708ee2da41788b108723162c43d921706e6537c3779553166e029c09b83090a7614c46ed817c86eb0c5c001812500160d543b696f50aee1d0c35f83750b160ebc43f4173862e0e440d98003024a0c5c2058425083e2b8c0058547123a1d9c0b980d12c9240aa212c31708160e441a28125084a1b1c91c88b51176484c3fc8ae5060206cca56829502360c6418a864728c22b6429c80a6884b0c5c571841f862e000c09296f52c9203443b683910aee0d5400594a1083d102e005831715a210945719239081622fa212c3170006002c1aa876d2dea57a40689649083f06cc815440b90ae2b6c2c643af8f120eba092c12508160c5c57a440b862e04946d08228875f0c04b1641258016000c18b8125163e0ebcb7a898316dd0ebe62d87bb10fa2b142c64125824a002c18b840b2b5e0eba205cda116490ebe4f68b24824b0c5c1d7834502490ebe00196f500160dd21c8c00b15a104960928284871306cc18090e286eb26cc58d422d86ea08b4b8d43758bbe43ca18bc1970005))) (q (ReplayFast.packedGroup 6 0x2d425f8044816b09d4103404586f6084404980d30192051a015c00300f603cc05e80450006006c1088239002601ec04984bf0f8a23c452c80af23f600ac05680b50186537c0aa40c3a2160a5a05accf519d633a4676872906e6111c06a90fb09be0612056c365018500ae140836512f25a9c17c8cb9005632ca022c01300f6024c6d080e3017a004c117801b00061f140578d2d005627e2009c1970006006c02280ad175e2554001801b015a004c5ee8045175e0d5c03d809317be02d45e0941f24a2231a05ac307052205ea009c003003601140568baf047a004c2078bde815b0114001801b068203a40a980ad02760d5c090818d01d6240c4099251016a04f2075cbc9179a2f1c0ad8bc4815b054c0228003003602b41ab80eb031b0d5c108830702f600044a38a6c82a70114001801b042208e40a9820f047a088c1898bac82a7000c00d8a5910161f14b0f824281d30114001801b00f6151c05e815301d225545de8bad0fea240c3b4822281d3000c0748bbd0b1621f43dd921d2b9a48349d4956d1c0d054e00180ad06ae03a4075c0eb12062f3cb7f8bcc81d72044409921324a21114a0f8bcc81d308a40698307150e29b40bd4045850e011407481d3008a2f540748bdd247222fc42b807b0a8e1fd44418bd281d301141cf80bd8006006c1088224808b006c00180e9017a3684143821100f6024c34184bf11b62484075811d0a8e011208ec21105a6236a075c4bf01920112074c0bd1b420a1c074811d01d5051e085825b039e08ca08ec003003601ec04984bf0daa0ae406489fa81d70d1c4058e6718161f045e640e998025bfc5ff40c981d603a404985470b96034c54383bf29b61414221814f29d2282c56040bd800601ec07982870006006c10882390f8a02bc15c401b832e006a041c1ef03ba32da00dc01b017a2644001808300f6024c25f841f06de162c0ee91ad10fa035c07087bb02165aa4699401b832e047403d80bd0006024c25f8147175e2f545ee801b069e104c2c58bd710fa151c0648f2717a60bbc18384a517823fa410283b6828f02f44e2413b977a104c5db411d80f6020c00180f3897e107a05ec07b010602f46d080930006065c25f841f01c603cc1b7811d019204ec91c813f916a22fc90b878d032628044fc413b85ca34ca08ecd390a8634b2079c0930006038c6d0811d0192321463e80f318f5038e1b280e2823b31fc46b8ca2817b065c05e40f382a648e205ec003010601ec25f841f017901160228bfe817b162c4c180f317b9020e0cb8083017a04740a38003027e264409d81dd235a03846b7413b93221bbcb7f84650036336a08ec0bd0106051c03d800301260a1c07186d5023a04ec6438d2b0f2234d209dc13b08ca28f41cb8d32827726d41cb8c84817b02f40418003027604fe08e801b0daa0d2a09dc083028e01ec04980c3860625e205ec07b0126020c0a380e31b42047405e875d18fd02f6001807b050e1b542bb8645027602bc06180bd13f21ee43dd9217242621f42c6813f053a34d209fc7b9242600ac69780851afe034c3748a61005104ee330835b097e024c120823f0216084c07a800d27c504760a386ef235a321c0708d3481c70bfc4bc40ad977a5bfc5df4083832e020c47d899117be2ebc1b886ef0035020e14380030daa020c5ef8b9b0dce2f4a041c34705fe171422d407b8106000c03d80e30422091c056819712aa236c08e80d7027604fc65d818d199d04fe001811d068e07041b28eb882772ec44c18be880f7065c09d808300f604fa0ecc513102504fe09f899106de07741b7851b1aa504fe1a3813f06de299c0e0c9831a3904fe2d68c7880f7038c00181970276020c2c2835b0ebe0afc8638577027e07046d0899100f60dbc65883ad197507066a78c8d0f22352a09fc75f057e15dc2a884eb122219841ad81c1266a08c43ba85e70fcd04ee0cb8003010604ec09f899117622f440ec8be8827f04ec0418bd1173a10945f4413b8106038c0018585057e2e742bb8be51b4201ec5d84083832e04ec07180830b1621f490e887b24ee485c001821112aa236c08e80d72c2e064c1b5813f247232fc6578a7d050a330c10d8cbc827f084446d80d71a6633cc53e82851a7e086c694413d97ba201c5e6413b81c6000c0418211032e255446d80d702762ebc5da858910f6221c93b881912062eb453e82851772086c5d9413b93060d1c00180e30106255408e821111b6035c0cb8bdd17f20bfc2c4845b10f60d8493b8bcd14fa0a14602821b043904761ad86610ebe389418b4083832e020a03dc1c100f5020e07180030b0a04ec09f82870036020c03d813d03de0bc41b7811c827b162c43f878910fa000c09e8f2705de07645e086f520f907661b1879880f71984488875f09d601ec161840b03b219fc4ac413f8276038c09f838f04420a3c4c88caf198e0da40ee428f8b1621f490e828e871f038c09f813b071e2f745d78c4b17a90e3e1c78991175a2ef41b482f909b50e3e079858917f2369c733413f80060d6c330875f057e13ac86385510aee08c4057813f0b1621f43dd96a713f20d2e2248cbe827f17742c7887d0f765a9c6cc413b81c6000c09d808303820c1c2c5887d1e4e04f4135813e827b09ac5ee413b81c6000c2c2813b06961b5409e434b8b0a000c071813b0b1621f490e8221051e) (q (ReplayFast.packedGroup 6 0x15b431b8901111a1f443958615048916366ce87b88007000c750401d800600722c5c0031d2516260018eac8093000c02445878006573a2c2c0032c11160e00195de8af3000cadf45598006397a2a1c0031a1114e60018a1e8a3b000c491451b80062cd2289c003161d13ce0018c1889d3000c5d344df800632a226dc0031ac1133e0018b5c895f000c25744b5800631ca255c00319f112a60018cf0894f000c68644a58006343a248c00316d911de0018bfc88d7000c682445b800634da224c003194111160018d72886f000c63044338006359a218c003180510960018d3c883f000c6bc4413800635ea207c00317cd10360018bf08817000c5e543bf80062eea1dbc00317b50eb60018ae08757000c527439f8006350a1ccc0031a4d0e3e0018d1a86d3000c669435b800633721a5c00319890cfe0018ce08673000c671431b80062be218bc00318610c560018c628627000c5c8430f80063162185c003189d0bc60018c3e85cb000c62f42d3800612aa161c0031ad50afe0018d648573000c680429d800634c214bc00316cd0a4e0018c968523000c64e428f8006320a144c00317ed0a060018cd884eb000c60342578006355a12ac0031a89090e0018c08847b000c6b14239800635f211ac00316f508ce0018caa8463000c632422f86e60e3446387c71afe06443748e648443088486c422583fa07c48674223a26a43fc0f191708443458c0f3910e80db01b472a421d8a921694221421b8dc21af207bc0a101ee56b2044ca170111083e3b292da840f1c0c92641f9919a1f34465878b01c219dc3558257093d07be00181991a850776398873300590766061800319062f6c0018d31198a00742a18d4283a7000c6a295831a8501d639487d90842485c90995532a9a35fca5786f90a1a214c04f849500e9070624a8852818709b406141bb8006397c73341a580063a8473340c3800606ec0d2818d038206646318d7d180e0bfc19e80031ad6000c1b296771132204465492170422030c46d41c183760bfc91c88bb0f121fe4363833d1cce0c540fc41bb800606340dd819919c106ee001818d03322eec00183650376573c09d87848377137409d81ab86ca0d04b3b865703b220420d2c18d0332069400183671126399c6bc41a580060d9c66f89f519c21bc4a308673118e23343dd87cd17760d3c1b381a4834f0c0c4099676834b28eca22418d8006066400e41858006309c63186cd18bd05c60b886bf10de368c8f5417b80062d42075c013000603aa0adc33f02b6472c201919482b7101cb56415580061b84ae791f682a7000c37081a6828f000c61f81b3198904fe2e6960e827b0ad473a413b80060c0c1808cc48243000cad8411d80062c3c5bd8ae12a1a2d9a08cc00319060c6c5ed410586f6073c9c3943a81e71c9c43140eb84da2be2074c00319e221c45ed40e3a5d62ad206ac00316f102c60018b228107000c5708a4d1669010e378883c8047000c6cd401380062d12005cd6d0007000c009800b0106008c12a402b919e0ce420440038026020c00180d50162132401580e9008610dc5de40b1805603540218787162d00ae021802b164d010e00980e30162020c0158003008608442c5887b242603ac079837701d256e40d240f3930603542c5887b242603ac6e08887103256dc67940eb81aa162c43d9213242e000c021802b01d603a46888deb034903ae2c588871032260c0158d4708623442074c08306a625442c540b18162020c1bd80e3000608441a9858b10fa4944074827515c503a60158b7c816303a407180d5112602c2074c0e30056260c5be40e38106000c2c5887d0f7627e405787c481bb4cec59440d58006004c3d640838026020c567802b01062b941b880030f5a00ac3778ae48107020c06a899113062c4206ac08301aa00ac5be836f13060772041c0dd01d2020c07188f50005038e01580e3132103a600180dd11ea5aac06a836f00562d242e48b2681c72c4c4498b0281bb03740718991161656bc58840e381ba03540158c9316262df4143839881bb03744c88da11615037606a836f00060d6c3d6802b2c96050459c826b16921db451940d58b16250443d40c9ac262b52061c0d71c0500ae009802b04a902d606b893681071eb4001402b816a020c00987670056000a05ac00b0616391a041c08313fe000a041c013016a26443b38003015a1eb4568836f010502d60098767000602b402180a7020a06ac05a402b815a00aa05ec1b3204100ae021802a816b21c458040ad86a628ca042c345052501ee18f96d6808b0e1c352402b86f21db41aa88ef0cc213ac2a88e251445006e79387c68027065c02280ad0036000c042802b0026084403d80930d0612fc46d892101ae04742a38541235a13cc187836b082633b2022c0ad0056000c00d818d00f612fc0228b430b1621f490e93a90512331a042c0b50056004c001801b042201ec05680bd06ae512406480850186351c08c8d2a81870dcc377941f0185032646388cd24a2215c69488831a65030e6798ce919de08d42a08684817b00ac05a80ad000601ec25f801301261b5405e8cbd13ba32bc65f8cc719921bcc252851d037502f605e8373027e48e46798d291a661bcc06e40bd9a8e33d491c836b027d02b6009807b012602b205ac02b0026000c00d821100f6024c1bd818d015a) (ReplayFast.packedGroup 6 0x65c28940ad832e012628e83ad049e146c056828701620d3c06a82350092074a06ac19d06f20674056835104e2132a058c24f002502b6127851b015a06741d680b1068e165c2488209023a0352104c271033a02b412783ad0a3602c41568273068e0dac3939437046a0de42c087590dd21c0c37e957b1b7a02bc1a989cb0b9e144c120820910010ab618d851b0162165c24884d1068e14ec15680d5286e08d41bc85810eb202c406a86c70b2e124417a92590842046c19884ce858b228c99542ad8162146c1d6811d8aee23fc11a8049023a0ddca3d424f815a142c0ce8271075a147496d8235049e02c41cb82c501a902b60ce8271075a029c0568235058e02c41a480d506aa0eb411a8a3305590b1e11a88d5055b4cec28d40ad814e06741d680ad0162093c28d8deb0dea05043e4880305f60ab2127c19d04e22352056c0a7033a09c41d6828710e2146c16380d50d8e0c24056824f06350ab616582ad0a250b1e1d688710a36067413882c586aa28ca138c19d04e20eb4058851d0ece1db411a80d5052f0d241cb427184e2146c1d687670eda08d41ca80d484e30eb415b851d00261d9c1a78235009250dc0e9c1d3283d093e10f80b1060257f41c441b98cba06e436d943484931dac2c9421b8b120e620d9c14f0e020a0c9a7821a833f115c1cf408586860d34178408382ee16ba009c01301aa020c1cf80850ee2067c2e289550241067e0098083094e02143b880d5067e09cc1cf82f906c2030c2c081b304ea137cb3b86831022485c3ff8adf01ae064a042c013010603542538085033e0e7c17b83410d0e25542e2419f873e048613584de810b004c041839f094e0cfc0908085083e067c26f81b384e60e7c1b08275142a574c11c84450b020b0c96b81b30f92200c16282c7026e55e20d9c53b04e60cf41b092d701c21f1c3e587c90f16200c124824f0fde153424f83d11035067e6e48239142a09d2075c2110202041c0cf8c7104b502160098083073e035428580c28107004c0cb80d480270074009808311ea13241d684910a2603ac05880852ae903ae00e84c904e20f9a041c01d0636020c40a83ad003a144cb7a84cf1b8a02163dc921725ae0a5a041c01d06365bd426783550eda146c05883450366021424885770e861afc33494a280270074009854701061d7c1a0868c8107007407586ab003a138c2bb849109d61afc009851b0106255c05846ab80260d042a3868c81d70074075468d802608d402485dc8d0f08e4aa0839e87cf012408e408390ba0f9c2488083014d075e0eb966a88e71b14a5542edacae0bb42398fe0872716ec1c9467993fa07ac4fb46778ae60072339cab11f6607864a781e10f4519ae4549342806f09ec1bd82ab21f20abca889615006e1b4c4974669ad321fea333d2b92d19153e2a783718622014490f436386c60a3c1b8825486c70d9c1b1823282ab1dc40aa46658e521c9c11c4661869612a42cb845a82a71dc40a94653ab5a3142323c04726a918d696183c9008e05f220cc399003a10640f7447387f63fd2208c5bd0c690bb62038b9680fb01f4176841128810aa61be8e8283cf44540f38222836f191c4ae82a908e506168fd82b30bde0612099c357036e04ca325d14722b6117c81c464792ba191c20183f51fc5191e7eb83fd230519166da93ab0e55190e3c1840a8c631564147836f076d18b61839508866b0cd456442d985b252a2314c3030bb917ee263886a8bbf1bc42eec367201517662b989c08bab01349d945d1a23a4664129906a8b83148c2e0856c8b9359546c54315862a007418d433388c6414203bc07701dd0aae1998001055516fe3628314808b12e402242798f0209e22a3c3030025115e1cc841988420bc21f5c38714d10a962f485ef0d51074e46388cd288a1eec90e87cd284e0a920e5c25506e60eac0e98396830b01441e7412b85f612a207cc28f039612a2062c547018a03e40cb801d025648343dc87bb242e204c0c284df25ae0b0a0c2c01d2cee0bbc0c280c30242562453e8238830b59dc177801d04da0c544aa823905ee5624253412b825603e2097c26b052504ae3bd87bb034d041604381da81f3065c1cc80f908b6065c00e93a7073d03e60cb801d073e3b840cb801d073e0e941f5841908ae118c0cb801d073e1dec3e188c110c20bc41f5863f0d7e1ee490b85ad053a084449f81050d8e03e41a5810727a903e600e9097202e1dc407c8936820b13149099217032e05b4097812b09fe2a1c2a888db04aa35fcaa98d9d0a1a1092062c3a50a8e065c25c85bf018a3b841f586bf0c7e371c9d3845b131605b4b8140c5874a16fc2d484b9032e00743bd8ee107d61f0c35f863f1182371c13680c50186061429d9702818b0d9413685a909720fac31f848101f21decb8081371b8e1eec4099677020a58f4062410585de09ac17b84f3020a0c5a2e2c26d062916fe1d285a9003a0c540cb801d04da0e7a2d6c28f25ae0a722a3c5ad032e0edc1a0801d04ea1dec3e188c10a16030c3dd88130e6e1afc1d289030d8a102c23b83072df204c41ab8505062605dc2a389d10842103c3d3840d097229c22d6c431003a09d43bd87c31182065c1db8341074a1cdc35f86c70d8a0efc4ce84768b53031c33184b9090110be21780470799163e1bd87090cd1091626885730e5a15f460a886d1b5e))))) (q (q (q (ReplayFast.packedGroup 6 0xc5e17b8316886f0c4c13484e881c7038ca1441e585e20c5c21b88850625075e1be827b03ad062e1fe93690c4e43b430881e5224504ae181812a817b02f40248ad50afe2d242be80a7031612bc5a085af2832298c28a44af80922b542bf8b490afa029c25785152dd6231c90e85450b5512be02480bd03161514531418b815e062c5a080490afa029c2bf8b4915aa151428980af03162d0402485450afa029c05e84b7167e1574a32865f2d8e164c75b93f3253a0de4257418b817a01242be80a70afe2d2456a94191d8214541a28b16817b062c05e459198e24a2205ecb3d009215f4053857f16922cfc2238ad506e602f43728b40817b01242be80a70afe2d2456a8545017a144e28a96eb249616aa05ec0490a8a144ca328aed01720124a328aed162e1dac2a895f70179062e02485c9168216440c545c980922cfc59e844715aa15fc5a483730afa1b94053418b815e01242be80a70afe2d2456a855b01a2519428a96eb069e231c55f87bb0d7e062c08d8a6e8b5f164402445ab8092156c9d492390d7e2c5c0988a6e8b2701242ca8ad50afe2d241b9857d014e2cfc2ad856f0cde1bc43a8950d118e2c0c33e8681124a270c28a4589830205fc4614577a8322d022a6c553158250542ff454784be583a293c04700660f2228ed1bd23a20fd48cd40338ade00ca24fc57d093e5152257c5b1235510165808b13161650ac58843f387e612ba1d9c3f307650ec61f983b087bf0fcc1ef42d387e60b4a03ac40500e9128e25180748807100c03a4401880201d21d4c3a900e90ffe1ff807487fb0ff403a43fb87f601d21fcc3f900e90fde1fb807487eb0fd403a4407880e01d222bc62100e9113629d8456866f11348db424f8a6e093a19ac3370669112e1b385fa885710ac225451ba4061722122c76104891046a5e841081870e0c06140fd8ad603f228ac1ef168d0d161a283948a2723cc1ca42ab864a0aaa217c5e9085d13ae2ec8394840f1604103424d849a0e5209ac28702690156096805489c70d3c4a244cf86e6212200ac1dd0029132e0ee86b889931d9439544aba6265bbc0ad44a78bd20b0224fc56f0afa12f4268921f0c32140494d800d023912462d683b682e702c40b94489a69a13446f44483a4e22b1c39f445789a236b49a68149044d113685c850f23d5112e2a292b8888715ac6f94441873e0edc6de935d0b5910f6a4f856c883f0124592822f164d103e56a8ad115c6202c73343e7901e3cf4241852f089a37c21e9c5210a4e0b321d6c89b02e10e9e268938b0ad90e8e70b94d081eb187430881b68033007c00c80f482b7056c2218074872f11847a94395803a01221c7c6770ae601221c4c00125464fd423692a884e30c4c1b2827106290de61e9807486ef010c05343558d2e10ac64c43538cb60e1c0ee95e2869b383c1c3434586b20cf63b590c6866301d44c792a316410bb622082ed00e90c6e15283cc8603192c818845d206906de21e81b700e90bd6b5e8074837b0e9c03a417b8b9e31c203ac17b00ea06f212bc4c7088e1452127c57d09a21e846c7882c837b093c1c7417b8336065c0bd407585ea597c03a8257037a06645aa41bd9556095a03ac2f506362bbc180836700ea1d3490987d880eb1ba4180831b05ea0d9c394825715de2d3456b8269160a1f6403a8dcd242e484c05381bd2a9a554c3a7857d01ae125409b866f248e214c948960086030c0417a8b5286370c6c17a830116a60d9c733431b85ea2b5c18d8a1503790c6e17a8b1907062b5c015966086030d0412b876b060215cc17a836706360d6442c85d924e21b442e3833116962b5c5a78447142a119437281bd160a029c541858e86630bd45a6431b84ae519418082f50fc22c641b3893a8603095c3b588af096e0c0417a80a711262c62180c53f04910bd60cc825782f6007412b840f05970d94138c303246a09c2163d1f723da1c548fc42ad86e6485c90995530e9a5bac09b86e9097a029a138ce67035509661a18367070a204432b88130f7648d47338488849f066c0cc8b3a846b154c889421b8afa2372104ce692c1d077e5518ad883a34fd4b6f41cf888e26aa0dec4ab03322caa0d2c3cb2e320f2208ec8890be606bc27b844d079503fe26388b511765204a634037832e12e425081a5023a0dec0ef86951d96069401b81cf03a204a413d830702021a5407f84bf04c20c8410c952d037a152c62a41df834a00dc0e7837b04123b2c0ef812904f60c1c10d80ff81fe4a5caa3421b8412077c183837b1d9600dc0e78129034a074425f8985020209ec1bd84bf097200741308321043254443368627043508260cb84bf130a00dc0d2825904120c1c349868f0212086e0cb801d097e12e4083819f16423e3c9518303131e45248bb882f207d082625c84a10239077e25084b9032e04740d2c01d097e065c032840901860e7c1db842506960d2412a86830e2100de1bd80370422495c12d869503bd00de0d2837b006e096c12e81df81fe074e3498ab0806f065c25c84a1006e0c1c08ec01d01860e7c14e839905e20d2c10d81de806f085c1978197003a50ec22593a3146a00a401b813b01863ee40a38fb3074500de197943b0432085c190837b0252555ca8880372c2a1b4c2e6811c834b1a542d5411d8c36183492b866d0d4103569908ed0816302c40d2828e8163) (q (ReplayFast.packedGroup 6 0x38c0f2826d06a10f161e283ae87870ebc1e183c592ca000a1e1c1970256038c15f83b50c7e0f042ac80e48783116c2128a4d09510ebe0cb80e300060eba1dac459076e190c218435b873e02b407183af12aa18c415f811f86b604ac1a78351023e06ea1d7c0c30cc10e7e0568002873b1a4c08482f4857f0afc02443918dc246f215fc2bf003a065c1cf42bf80260e0c00140e381c6004c4ef8002823f226408f41bba46a112208fd235057d038e0718391000606ec08f835b876e0d6c2c585590f09047e8858049069e047c3629463000612a41b587350b5a064c4aa868306fe3b2c06b8a35284e067c45f84b90f1a3a642d7411f8006142c2ac86c5118a1ddc77088b50a720ae408f8123242e064c0c8806101b6286a071c1bb07220124001828701c6116c235839785f206aa1c8c4ad03750d6e3628458837702b4001835b037619821adc57906960d6c2ac923486a3116c25484250dea11ca0f3c1e721bd0c667e0913f07fe451218ac57127290c3e8e6919707ea46e2182d19723ca0fdc8dc43018a8a05b415892f685d719e48c942e58576430a16cc99312de0b5e1fc91be85534c2c9328484852b46247f483f923550a260728463279d0a1687685a321cd09f6201900d0b463fda138c2c109de09662db80c7002e4a6a125cf19080e3ce2106c20d1f9e45841fe840722aa4da48b9420d9f9e4524201916083af1d8496d41d59fee0ff48dc418f831e0fd41fe8fdc831f3f9c201918682e706f42638a36828f15f42848aaf0bfd04d68cb807523c904ce20191968243457c7e683fd22a5043e32583970601031e2dc83c108a50316062856f0339031695c80bfa33e47542018ffc808b01142a9814f0aa214fc2969291008a15bc0a7853f0b3615c41838635017e056c319827b07ba0c7414f40bf808a14fc0a7854c808b0124423814f060e065c1c7827b008a4a446ed83dd05d20c7428c810f02fa046c06280c6808b065c1c788470ee202fc0a785510aa614d429687090e0214ec2bd84b9070e011435488470d1216e431340bf908e053c8858307032e0e3c13d85510aa60e74a1d858f0ee21c0494d852d0a7615ec25c8045017e0fac1e285cc806f15442a9803681ff09ec07f862706a20c14b44410fadbe07442ba92a281ff000c3b840c78ee2467a05dc3f91f9d00de16b852a802b000c1618015051100d60b984de802b09640054003809200dc05d8003003a00d415b80d3002a10dc06384df084213ca063c269062a0c3c73392d70f8e043c213824b039d005605d8049003a00dc0908049006e02ec001801d002a030c09d8a450b0e1e1200ac37d04f60c1c07f80c7255e1c1400a40c7860e0df4099870503aa17d4063413386fa3b0c00a905481ff0d5c17540158c021bfc13d837d0eea005433d8442818f0d5c183827b0e5e075c0ed891b05b2170c10986ed025204cc75f40bb809229f405d8036806b012401b803514fa02ee0618955013b09b41384035803a00dc01a80c70972193c33185a9013a3cf42fb82a90eea19fc01680bb0366030a05dc3070f7900d601b800308aa0d0415b843701fe0c5418784f31cce4b5c3e387bb243a043c3bd8dbd27521ce4106862f006a02ec361879e81ff00dc001801d06fa09a426f81730fb20c1c90b84b90326064406b813720aa59ac38281050b3e16ba07ac44508420b92069c29304d204ba01bc0490037006c1a583b7003a0e7c91c88b5242e16b400e839f069648e445f878d11761e2442f87f9116a1b1c1a783b714fa109409d84f508b600dc1788147052a0c641c88399026a115c39240378d06485c00e839f0e4e0a14a43829d0732035c2238853031e1434390401b80362554178830704f650ec4238425003a0e7c1be80370d063b2c13c88bf0f1a10646de80af01fe116c06986c9005228d41d792af261a0f0c07a838681ff22ec42f86830e4e1b1426380ff09ca15441d283b5107e09f42404279803a0e7c49c942710c218fc22d839901a60eba00dc01b0539043e1a787270f7648743f7877b1b7a4ea4a138035021e049c360827880370edc147836f003a0e7c070801b05e20a3c1db836f073e12cc0c9401b860e006c0c946d786f2126a36aceab2ced0356183840906060352367c36505f22262366c2ed0b4a3ff436683ff23d919e67f983f923690f6e1ed86788d9b46d42d091be8c570c749c144c38976130a097c12f073112fe315888a897712fc25d80488d7b13dcb2146b9950a474a35bc091011638b2358d28f06751aae37081708d1b29cc18e92888d0f41c483683fb20e51a0682083f7208919de90f969d14dd19a67ed83f51fc918868c891b307f23fc230ece8f0cf616f2074c0e9069517ee10b821101951766a2780950c8e01047b38dfa8b93095437d84a88b5f042c02445ab8afa4aa226dc2350bfd10361ca927486d32294169423d801a0f32097c4db0b5604bc7338368825f0c2c26d812f0092255411e840d04b30c0c12c45ab86ca103226dc39509b5164e156881086172bc40cc830a8a271dc4012450fa15e4534287916a84531f1c90b8f27102239b2010c27b06ae54d4108822927aa0dec010823a895f066c024447786f241ba22cc0e315b903ce1778f2681c7066423b409f86ca0d0c393942701c603cc26388b5117e048c51b92171d3e1e340c881931b7a027c4d1845927cd) (ReplayFast.packedGroup 6 0x2beca1495af11822ba440c884712062baa0c4c049159a28544698aeb15d20624573876b15f6360ca144189952a1ba4314417382ce01243b58057014e12bc5768049068205cc57e8afb045e2b320b9c049048a291457d8aeb071a2a820b3c04900ae029c0b98af5095e2bb40b38afb2c222b34117838d15fa204c96d971315d505ce2578aed02ce2bec02b80a702e62bf496d8aeb02f70d843bb417386ce3a220b3c4af00ae029c0b38af5009215cc576857d0a7e169c566817301d62bf20b9c0490a7e2b344698a1515d22bac93984eb0c661b442e3416795da012442c8ae9048a2b3457e809f8b2656da02bc057095e2bb202bc16700ae2bec566809f060606aa02bc16715d201241ac817315d627c457e8729291e231c566805715ea131c22593ed106a124c57941739d522b320b3c2ff02ce2bac37a827305922b320b3cacd06ca399c449896d15f62bf41eb8af4825f04bc05c811e825f02ec57881070176082a08fc0bb020e047c6268b3c823f02ec261971d020e03ac250811f088e04bc5a48afd2d4e503c3df8b7d107615cc3b584690c7e49c418e9296825f02ec083811f01b6037c05d810709865c7408f84470976128412f816715da256ca0787bf0a2a20eca1e812e82cf02ec083811f088e0d041b9872909761284b5387b90f7e485c90988531d3e20ecaa9811508ce0ea43bc87b507365bac0a2412f8ed64f0c35085e70f39047e59f826d15e5042659780e1160104065af80b915f503d60b3941e81d702ec0758aab009103ce2b98e2a81d7041c05d80eb0afe12dc3b284bb094203cc337875b0eaa16f418e80f502025194084812f16ee2cfc28a87c70f960d3c3dd878b0312047c05780a7145e1bf40bd412f84d6042208fc0e1088e1b5a084c0eb0afe1d94079866f0b7a1d6c18e80bb096e041c1af80f5020251942b084bb16062c045888341023e483408d810916021cbc0c89635026e14fc24f87771615047e4d88b008203041c07584b70eca02ec250811f02022c247528ae7088e5a9ca0787bf162220ec2b9943e823f2ddc9ae895a82030d0405d878f1d0a1b3c57540f5967a09ac58340f3820e02ec07580f10afe12dc3b284bb023e187410785bd1936239c05386e901e62d5c07a847681e7128405d84bb0202519409781cf088e0de45818b110932261c0b98843035603cc57f412f817612ec59f8b69130e05cc58e8b63026206e2080c4a101760404b8e411f894202ec07584b7020e047c09781012e3a166c0ca81cf0405065607587650afe1d6c18e8755094212ec05d84b7023e2c245738447281e06545888a2f122206a2097c0bb01d651940978b0316222c041b288d70eee0e5a0cac0a72c6a0de4489412f81d6128405d84b7023e073c3f5411f96ae2cf45838b2d25ae0d04084d21710225c4a083c19b01d5040675280b9039e2bca07acb5701c22c1a075c0bb0091034e34288108177130425c80bb032e007404e819e8177041c08080bb023e034c341859081a7130408f80d3097612e408380bb047e4a8c08480f501d64a4410f819505ea05e429d8003025e04ac0ec80130c620c6479382890f8e12420cac4bb23e102ee084810101ea12ec0759291098212e4347869b0cba194408f80d3290e1ebc20893390ab6154418e83291b0a239405d40f9a2e645241fb915481d7042407584c1003a02b407c84df051e047c069800309ba12d417b8195050e06ac2744195803a00d207cc4c1015a09ac14e83b701c212ec08f8003095203e4212837902821bd40ca80fba596145a07cc4c1015a047c00180d301d609ac0f0812b06ae03e414e83b701c212e425d85810a76079415081f501f6006411d41e5820241820f0c00301f20a741db80e10af20c347dc88f920c20a646dc401980320a6410986ed0f2e257a0e9c33125222ac20ddc5830b0a0eda08fc4c1015a007425c84a1020e040408481d303ca085408f82510ee202b41b184bb04ae144c0f08e531bb2137c15081ba84af05e47294251815a271c25d92910ee21e741984215820e07941ab81d30982042408080ad097212ec108802101d616446c292910d3608540bc80bb825602ea0f2c1d309820404056801d03ca03ac2898034842b12ec2c8868d0d324a8c17a41e589764a440e981090202041c26080ad003a04ec3b881e502f2057c18682d505a214c494481d883cb12e425d84c122f202ec83491552546094424b868d0521074e0848107098202b425c84bb0d1e1a54349823f254607940e99291073a05e409d80ba83a7042434a81d283cb0d5c4e393d50482576c10a86ad1561054e09d8152837b12d415c8465094902ee8aa80bb2291047e1478255053a0e6424e83b681eb130405640e3852606f422440d3809202160f280e306a212ec2a584b9075e0afc2cc969100060f0c04282f5130a047a042c3af06a2038c25d854b057e166400183b50972095c1b283c30caa0d6c04287350d260f041bf80d301ea10842df8736878704241a843c189761a743ab8e3d25a10b5e8cf82d71ff90d461e183c507820c7419083510d0609741308e4b0d45095e22d8425053a12a41cc86f50282095a1e0c3c306a21a0c351837f057e038c1d781e50b320f141da83c107d6332c197937487d71664409812b2ced0d4607182bf075e07942cc83c5023f18c408f41e5832e0bbc1e2835b057e))) (q (ReplayFast.packedGroup 6 0x46c0b5960d1422128404f80450d9a5c7c9488960813f03c4275968505b24a44349802516164e9c5884037801a14fc00e862d006e027c6dc84b70d32285c11f82d9252219ca04fc53f001a00dc02240798b8e4f0a022cffd12de01d48f6403789425c7cb4286cd2522071a00ec14f00f203fc00e857d0a7e1e8410d84db0b4e1c24a0a81990ae2011494d80c5001a58340d2815a803b03fc03c92db00fa067400e8037013e05d40b4815302ea281c1588357281259a4354409f806e01e496d80ff00fa053c04f810502da03e44e882b10a324fd408f4105817e191c18d409f833a0074183817902a900de03c807d09a214ec04f817502d602fc28183e1006e4da40e9409f8a76134403e814f013e376c0b48c6b28a9027e29d807900ca01f44b9814f017e05f427c8647013d03e609d820c813f0a941e5809f25225c3c174889b0e12241204fc53105da1c24313407980f214fc29d809f010b012400e80850ee1027e03c853f015901e604f814f00f22904b8380f881ff066c056409f829e01e4298809f05da1c2403e86270bd21474082819b0eda03fc2c34105829e14c434b87090c4e17a452080f30bfe1dac0cc8dc725ee26f4082411da37a1c6c8db409f813e02b404f8079148203ca04fc175029e01e403e97070332073c04f8071012a191c08e409f813e047628e876b25ed027e217956d028501e60a7807902ea376a03cd291029e027c174830900f2000c0794079829e4a4404f82e9060e01e40ad807d033212f4ab692910ed64bdc0f94079829e4a4404f82e90612533c1c58ac100fa1a443d8860f0c4e4da434b8e1100f2289c3a3847d0ee2066450b8e192c1d027e948809f0239031e96183cb018e13ba08ec15b1f720c1cab68606813f147c38482b50a4a1c1c948809f01f302b4079c771003a067204fc59d0d22019403e876b0d2e097c04f8627033606642f5960f137a4bdc425409f829e140c188816b094e17a4b87847907cd01f60a7807d00ca027c2be853f0b4a03e425e80f328aa1c0438494152536003408e876b2ad504760ad811d01fb092c6d540f980fa027c3b5807d013e169407c853f0afa01940a786e12c6203f40b4939b02e617fc298832306ae158c26b873d0d7a371c082c0d10203009c04c40fd8dc20c1c03e809f0b4a14fc0a7817d268a056c0978ddc81f3066404fc07d0092007407c86e1108e027a07cc01d148a027e0cb877080fb027c07c8309033a03e40ba8307013e4b6c00e86e10cd622a429d80bb0d4e04046f285e105da4e642dd828306f64a4403e40f981f2027c024801d0dc209ecb18814f017603f454a82e900f6041494881d1023f063c17540fd881a27942f686a881f3027c07e92910092053c29d94550aa214c4384870109a2065c07c81310db618b4280802d25be02ec2f040f9803a4ca4ab5813b01f103f604f814f147e0ba438087090a7603f4a2a85511c564b6c02480bb020209ec993829f1bc90406ab582670d5103f60a782e90e121c04b878a3f0a76376c0be813109f6040439680fd11350406ab595eb2abd027e0a7857d0a7e040408f856f0f424d3ca2a87010e124a4494d8017001a06a40be8131147e027c36f85b92e1e019444d84b708a506a6268857d029e4d3c2b7853f060e06c40b5824f0065047e080853f029e047c18393f729ba4d0c0d48531035e0bd20d4c6e10ae653749fb857d252206a4297838b09ae1b8c93841a9a536005c2b9872d0afa06a419181d71135047e080853f0afa053c0be9345023e0bd40ad92910b360ba4384929b002e583415393b906560cb444d80fd24ea16e40ebcc9908a5047e08f812f0d32136a097d2910f62183c174960d0e02075c4f2411f8afa047c94887b105d2583493989e4823f179c298852d0e0227942a98482820314fc2be814f0a9a169c0ba8ddb0a625c1c3808101023e2a7434c8482823f14fc2be8c990202053c29f81751bb614c438487012e0e06642be854d0b4e4b6c31a81d70b8e51949fb80d1156e48f408f81df20f204bc02b4101829e14fc2be81751bb614b42b385650ac614c438487012e0e06642a685a702d24b6c93a89e50d7a1b842dc85ed04f63afc18284b706ae2adc91e8100823f1a0482941018132015c324907915c6040408f41d786b2027a0e7c307033205a450382b1063a59341ee4173860e09ec079853f029e18b487c81990b4a593417482492c2903ce29f857d060e053c09894551bb618b204fc76b01e5026604c84af16790266181817315b2027c58d8a15165a0d041b28909009217742ef951d0daa1ba40538811242e484c1568b5910524f3c0918099152a3a0458341738706027c58d8ad900922d840b9837d049a2d7c5558b0716ae4b5c114963882e72d840b98b2c813f2b642578b3d06ca01247338b5f013e2d64469896d0b2e2d8405381d71659027e56c84af167a0d947338b5f0092027c5b0817307ae2cb20b9c4af167a01240e78b5f28ca05ca0e7c4af167a01245558b0715b20dbc075876500920be491a8b59110a1e84053418b9fce15142d091b5031e4fd420391c10bd2062a0dcc23f00ad069e5a49713167106565728b7d032a062659c818902e506561b2834300925c4c3bb8813071a2dc20c4c8d7164e0d5c183827b1996069a0b9c26d00af012402b80a7095e2bb40b3834102e62bd40c48afd0ec2) (q (ReplayFast.packedGroup 6 0xc440014127a43e000a091cc990005046e4878002823351940014117a63a000a08ac57d0005044629b80028217151400140fb8a7e000a07ac53d000503a62b7800281cb066400140e38a92000a070c76b0005037e3b2800281bb15fc00140c38ede000a05dc4b7000502de2d38002816b169400140b38b3a000a058c59b000502b62ca8002813b15c400140458006169402240938c1e04f2046c0030ade2ab2043c087011a3fc42009004811b01d420191d6810f468c7ed8407232101b606e8b488093026405c8056806b01b4985402b8b46000a010c5a10005006e21f82f48033000c2d1801580060bb425086cc802723e4100871e80170d0c32b4003802a004c1a780490176002c1a884dd000600640cb89a5076e12a414e836b00360a1c098848d27521afcada842502821bd41bc80fb1bd5006e254872f072a15e41a580e92912109408d858109a214ecada82c50899006600c800b002a004c00183950092065c0cf83b709520d2c1b59239116a485c2d680b50325006600a8013069e012405d800b06a213743938003072a0a1c0cb83ab076e12a41cc836b033e255414e8491051e110422387c70f96038405b80b3091a1eec21388350f164ea449c877b09361b0c36086410222049c1ea816e80170054056800a802b02b400a800305e20e7c12a8395076e145402480bb0032072c1a5830704f650ecac488b504f10066001839f023100560018049072a065c1d58515076e006c12a8015052e0d2a00ac049032e006c12a83b700560462001c04901760e0c0108035013a0064001824311ae005419c80d70452380a00cc021006a012404e83830016156400c8e67077e255413584e8803302740248383025602ec2ac8021006a039431f93cf015e31c4a9a8343070a204c0058351010e0ae444288d708660a042c0853b12aa3c9c14d801902ea042a043c09d00920e0c09580bb0ab2008401a80e50c7e4f3c0578c7100160d4426e8343113206ac14380b10186084434182071cd100d61c183950472000c00940238606177a010c30307061d2401a8343072a1dc41b38049017654dc33786a50c7e039200ac00b002a090c024802100460072010c0150486002c02480c30042008e049810b015e0c0c0d6402180ca09ac274840902a5005601a8395001600541a185850092037c6de8187015e046c0858175011a024c043815d003a030c143827b0042045c18e832912fe0abc12094490d7e18fc39d88b5117a123490b883b09ba4b5c071823305261384a3e40218016012400e80c3050e00d41a18187023636f40578395002a0dec9ef80210dd225fc19082610cde03d4408802281eb0d0c2c283950cca485c90988651d3e380c0c8875109c6104c26383790a21037e3dd88130047161401a83430fbd002e01a80f50276037c701800b0046485c08a40df81ea06ec01a800b0276008c08a80df02aa553c15c41158f7222d43ec8dbd127202bc31f857927aa0c5a06fc0db01be0d0c1ca8665242e484c74f819102aa553c6bf94af0cea19c424a88530a1a1abc08a81450f6a1de4419888b02461b2c770415585f21292011c13b006a03d41a181bb072a19940aa8023057212942a18657070a1774a9b850d1022070436a40238686195c0a08413004617720aac0f5027606ec01a8343070a204490b8e0301ae204c3dd92130cae04dc0058049017636f4057810b0126021c0bb82f3067618ac46f826d0461054e1368312827703d42058243123200d2005c03501ea002c12189190815002e07a80350276002c11982690462133496b8229067104ee07a8035123206f207ac4a9076e03d421281410376064407a84250b9209540dd9530825f55b4495815a81eb142c01a834f076e0a7412a84a9072a19943b8941f286e231c1a5921d28521cdc22d86bf0d8214ec268813107c2140c1cc8551088e03d4850883503f209ba083c00d2765035680691dd07fa471201ac0d5072a01240f7823900260d0413a82c301860074049803505de1dc436a953701ae19bc24780bb02161a943f48baa806b012406a839503de0cfc11c8013068209d4161846505fe133c01a40d5872a01240f785c5072a01240f78239002609d416180d508ca137a082d45b1b721aa2054c0a9014249f207cc573159503ce26c85fe813f12ec739851f0b3a15f42b68001013d031e3b5801d0a82053c29882e9103e2a5435540c58afa00742a0814f0c4a385c34b8691018a14c4a6782e90a5e207c26b8927157903163488697003a053c2a08e170c4a1dac38089e5005a017c06285ff0ac6136431e8df311860cbc1948321043205f4548960d022d031634b869100be12ec2a081990ed60f9420a83ed02fa167409492091256194c11f805725ee2a4c88281f72011027e2ce84bb0ed639cc10e85f9113605a415586e0810b189434b869100be132a027c04f18cd01f60f38225044500de11680270615007600e803700fa0214522810701e50216083808480fb00dc2d2801c806f007405d8037009214ec00e807d029e12f4b83837106221c2494881a925365c3c00b807908da01942d540798622487c1b8857d00ca031a01bc07d12e6053c024853f006e05d40e78ddb0a621c2403c8aba806f00dc29f801d094201f40a7809f0d9a4a6c38482c6813f4a7c29882d90bd24b4201bc01d0a7e01f40a7800d006e) (ReplayFast.packedGroup 6 0x454298852b2716057c0ae81ab09ae1a4436e82b11c164fd431e8dc7061e0a540168611013211747d8413d81f6067c885808f022a188c51581dd02be05740a6843b027a14ac9c585670356135c35e8691005a382c31e413d822a148c4f282b123f6045c955412b81b203ec08a815703e614c4306812781be28aa06cc07901f6053c18380c503e501e607d8153033e037c03c80d90256049c0a4813d03ea18340a7959c829303ec08a860f082a0074ace8488825701e407d819f01b2054c34880df01ca055c09881f5082a0074049840f083e0d1c0a0812b032e069a0a0caf716f904ae26880e91386204a06cc0fb022a076409581570262282c9a6407981f601e40ec816902b501e603c84d101b2054c06f80fb033e05240a0815d0309052607d811502be4d3430c959d060e4ca20a0c0790be613f426880d901d203ec08a817d029a0524294814100024aac029844d030200cc2b683e308a200b436981c4828f03a401980fd001e28720a0c4d101f601e427e8146811b2abcaaf407989a2036407d808f024e05040d4816b02d201e41059291011a557a03cc12702d2134406c80fb02f6172c1f280fd00f105ee093815709a2036407d8115269a18640b4816b03520504095819f01d2005c0c0929b077a077444d8451005a06cc046833b2abd045e04e81812481041607d811502ba0fb42964083822a505404140d981f6079c0ae82ec813705ec569408f81f6060c0ae808f0d2e0fb40f9408f831e03ec0c18169022e07640cf809b01ca075c21c8105011e197432d85ed0be2034415892f70092084a047c0b3012218fc04780fb02d207640ee80d90dc2516c0f0802d0c6e0eb20f0c11503664c3c0a140d981be024407d816903b2045406c84d701061c040f040d983b2372c36e80d883c31cf438682b10d7621e4b0a4105830603ec0b4811703b2026c0eb8091031e05740cf81150246066c2f081e1005a19b40dd86bb261e04141ab9614820b04140a141e181fe039432e81e102de583a0f0c65d01f6067c07f818302d2045c0ec809b02ba066c0f085f105620d7408a80b70aae075c0c7863f011e38346f281511186085c9b6814283c317b493a41d989a207820ebc18302ba03ec08a81d7154a02da0ebc18f0306057407d8115003a037c9cd8a2a831f060c0ae80fb033e026c08a818f269a066c29886970421063e07d811729a61864306820c822f060c0ae80fb013618fc08a80470bde045c05b8697011e061423d83cf0a66198c2378531132a0d4c30d8142830b07d42b4818e830703ec04d8115030606140eb82ed01fa076407484d100ca0b340f590ca83b303ecb2a947f0c8e01941e941d7822a1a5c0a981231d1906160c180fb013604540c28697082a075c0a981ab03ce14ac8fd814d029e1ac40094185830617bc07d809b0c7e0454176954507ca07740c280b3011e0d340f583cf09a215b431b802d03b205f429781310e021ac4097955e83b3134407d811502ae053c1f881d9155e4c349f1955e83d703ec08a800f0c8e148421e418581f6060c04d811502a602dc0d58123043247ec0a3c17d029e051caaf418381ca045407d815b0d2e048c04d80bf0c4610ec0c185cf030a06ee07d814f0e02066a0c2c5091ca5060e068804920a1026e07f80e501f604540ba816b02be067c04d821b03061a5c2f281870376066c0f9927526d20f949af81eb0b9e03440c241eb833607cc1f2935f022a06ec4b98df70d760c341ab82b3046e061604c8dd1030a117c7c381eb205d061688f81eb1fb9060e07d817502be026c10d811502b60bb42f783e503ba060c1dd838712ea0d320c1c0fb02ea057c04d821b02b617bc0ee82ed033e05ac07f80e5022a08941838509030a03446fb866d1b3e060c3f686370c721af40939653079e57ec132960e830b04542e7835709ae087413f852f2b3a049c0c2422581f605d40af809b0436056c2f781dd05da067c0b580ff01ca045418681b30b9e1fb4016826701a20d7431c812703060f3cafd82cf2c1d026e0af816b02ea03fc07280fb003a089407e82ed02b6067c08a822901d2063c268812708520f6430c86d3013613da114c15b05da51fcb2a800d0cc657ec13b960e844b03ec0ba81150d2e1a2c0a981230cce02fa111d1d11ff2100c8cd421d822a596a10dce172a89086602892a681470344051920e842b045427b42118c320842109d04f20750846b188170841f45348ab83f522850836054918923020fec8ca40a9815246ac1fb91ca81530fd420091b6800702a400140f981f2000a079c0f30005027e04f8002818f031c00140c5818a000a03cc0790005062e0c58002841712c40014207862a000a0a3c1470005080e1808002840349cc00141f984fa000a0fbc285000507d6b83800283e7136c00141ef8c3a000a0f3c5ff000500ce019800283cb149c00141e1a77e000a0efc5ab0005076633b800283af0d5400141d38856000a0e7c49f0005072e19e8002838f1ff400141c1a776000a0deca6f000506ee53580028363132400141ab846a000a0d4c371000506960d28002833f0924001419d8a9e000a0cdc21b000506663228002832f08bc001419392de000a0c8c8e70005063e25e8002830f2b0c0014173a80a000a0b7caab0005055654b800282a71e840014141941e000a09ec96b000504ee53180028257)))) (q (q (ReplayFast.packedGroup 6 0x107407988c3012e00f485982bb229900f60d1806b0c120f7c41382e5210e42bc01e810d0ef100de00080b5000603ec8984035816200d2002c001016a000c07d913101f6000405a815d000a430a01ac083113500160d18001016a000c04280fb02d205d4072850b00ce00dc00e90a1006a0124597923d000a036c56940498d2648f412f912f160100de03381a3000202140ae817502d203ec285841d086a03cc4618097006a421c0f89098806b00f45104001800602140ae817502d2039407d850b011e00040248035239a449484a90b50a0e00dc2ed80672a56009c0544035809200040478003010a05740b480fb0a16027c0508035213a42f48f780670bb61174054403581f605a40ae80850006023c02480a102ea00d485780a5091642cc1f6803983e242e201ac0fb01ca05a40428003011e012404f80a1006a019c30281a308aa009c22e80f72b5a426c83a8097007a043412987790fae073201ac50b01f603940b480850006023c0248091013e02840338605011605d40558039013a371c1548105006902ae3028253091e073442782d28073019c01c80f720b241d42ed80a8807300e42e985e30bb6175c83a90f323ca03c46dc93d5280d00e603380a92032416401c80f10762091c3ea40a9807a04349be83b0813f01240478003010a05a407d809f01434214896803d0bb611741d88821109a0fca04fc00102ba05d407d809f22ce0aec85e409f81f605d40ae800300c20adc024858901160004047808502d2076407280a1091e02a493280ef00be027c1f6812703e5027e07d83a3011e045434f80b3013e132a054c5b107da00d2050c0a50576421c0509164814b420485d80a1807a176c22e836907610186b4182bb057a4302024c0010006021407d816902ba05d407281150a160074552923d016e00dc20083f500c2028405280490156049c05440ab87da5054b2789530291029689583ed224102868f383ed2375018683983ed20d90126129848f04be31b201bd125239e425485a850720e2019c302810d04a61f6c0a24001800203ec001815d02ea0394024921b006e00d2024c3ed0d2207ca01bc08f02ba039407d811501ae04ac02095ad030a02740e08dc7131a15aca67819b0a5900d68318005a0ce07c4839400181f60574072818307460604007819f011e000c0b481d902ea012405986910872000400281c1006e00d40c280a3131a066c3554005814a113c01b40018302067c0ec8001014a0012000c001033e04542b6889b09ae5cbc0b8404983e6108c3544005802e003c08a855524ca533c31d80ab016e1d4c344825b0c560c9c6389615037d000e07d816903b205740ba80e500e22e9400e81510b12230c00188a70c2e00140478049084619f435480c70e0200b404f80a5089e040201bc23f006d012600e80fb03e61a44739400581f605745d284bb0039000e0b480fb02ba2e940a8801d1186025c2c482b7010a05d42858003213a459c85e803d021a001420e85312376186c034818e800b03ec285808f239e47bc2ed845d076220743d9814500d200148dd400381f605745d28003003a1074047800588461a8a001c0fb02ba2e940b48151003a230c2c482b700e202140ec817501ca142c29881e70dd24cbc30d82df05b61c04262856529ce000c002914d210e01a4301803f821a00269a383de8007085c0508003203601249fd828b25ee1b8485f4005842e025c038800500c201a483680a10006411402493fb05164bdc1c84005856e063c849860307be209c415926f0fa61edc0a28009000a044c0c990830bc600fc1d98455032e427c273926d10b617b435984bf2135065e84186bf051a0ac40da821f01a226ec80c4193940610e405a90a0831f00f408681450f6a1edc3d5877910561f742d981a107be439c16e91bc810b05740ba816901f6142c8a190b1211e04340c98197174a00740c79181010a01a48cc81450c061edc41583de810b065c8538084831f03ec0ae8197174a00740c78423083a429c06c419781f605d48a181e92239064e85882b705762e9488e418f81f605d48a180e5031e107400e964f0a1243940f1911c831f02140ae80fb02ea450c0b480e5011e46240c780730082061424391950e32467428f8e13032607b488e4193903e142416f8151120d021607d8edf02ea450c76d80e5032e01040c9808f030a02142439195034e066c38c919c834f02cc8cf419b82ba010403981690a3e384c07280950c2a03ec08a80b7113653cc3a980a522ea1a243a286b7064e096a042c08f0082057407280fb022a14c40f381f30c26154c2b18dc7142e56b404a80851ce5065e07d80e5031e064c8c4418f81f61284047812a830b032c06880a50381049e298860d022a049a0c1c00f002e0252041c563010505ee1fb91ec8293450c2009162827b03fc03c40d9811e1a8a05fc0d90c1e02fc313412b8902040205fc0bf02ea05a4aa140bf8bd6179c06c860f003a03ec05f8e0d025603940b5815f2c7e594c0cd8691137a0822095c01d0a12179c2f596b71d16550c07d80e502ae066c34889ad04ba583a05fc0fb0bd2037c05f40d981f6045406c812b027a16dcaa1815f024e07ca09ec12b00f2023c07d8115033e04f406f80b7035607cc2aa852b02be27944468e0b166504f609580d900f204f496880fb033e03940958079011e) (q (ReplayFast.packedGroup 6 0x14c046405189760bb4294815b0be605c2018c4bb01fe01e41e7402f81c612ec00182ed0a4255140ad811507760ee452b81dd022d001e07184bb00060bb40ad819f022a001c2b185650ace135c28f86bd02e1001e00180e30976056c028815705da0f94aa2808f022a001c04e83b903ba045c014812902fe11e41f3812f0386557a003c0e302ae045429780030976056c07f807900a20bb41f283cf006201cc25d808f0d5202cc00180e302b603fc03c91fb00ce0bb407281fb000e4ed444d917501321184017407389760362033c5f3097636cc0d786b524ea24440cf870a805f00ac81b802f0056412a017c02b02ea08147c1402b81f6042c07180e502ee00840b08179005600bc03d806728820644039406780ce06da03dc1d3010901ce071807301f6227405382e90086021a033d2b900cd00be015817902ee039407180fb005e26dc03d96ef2882208a03dc02b004201ec071818b23c20ff4807407b81c6042c0bc80210056047c9fa820280d31c3c309870b06f6576a02ac70f0c261c2c35d82e2805f05e404f802f017603ec08596312682038c1f486e101ca0584015811f27ea23b4444805503a201ec1bb91c923c60ff4808402f81c6042c07d809f0176072c1a280e10cbe046418f831d29ba00bc1f49341031a05840bc82e701f6029c071810b06ee059c726806904560de49fa81f6813f02ec0aa80df02de05dc0bc80fb01c6039407f8199013e028408c960e8143038c085811f0dc24fd447688890be6015493a81d1063a05ca04fc0bb01ca0554071810b01be03ec0cc80a701fe05b40bc817701ba26dc033811f0bd24fd40f782b1013e0bf46e7409fa5ee39341bc9150812f134c35a81bc80eb36ac79c80751db5024608a80f5016d0216b77811e80cf0244033808507fa401a048d1d9236a0ffc7f9408587f6019a035d3ab0d4d016e1c780e1153900be048805b00d60ff48e6802f01090246017805b235e0754042c02b01a901ae017805b1fda0754015900c80b7008405a91f2805f00bc02d8085005601ac8e64085816a016a035c3a502663fda02dc02f00b607e48ee405b804247ca017c02f00d6016c04291e480b701ac048802f012e016cb7787b1001a5a140ef846d027901ae04880bb005e468430780a100d50246017809700d6016c04891a10c1e027c050d18d023604ca04fc69d234d0246428811501220694007800d253616d42db83c709ee067204bcf4d1dce17a443a406b805e3f649b48ffe805f01ac7ec802f1fed022e2f9864d0796003c00688510b6a0852041c6192882024494d800d034900be017811127ea187c9488262805f020c27890091b6a1c54017406b811601aa048c2712585022e30f808501162274151408b880e02148e6805b022a0e240ff90f281074a7404183e8810b03ec085811b253a020e2db823c80e7042c07d83ee80d7101c30f813500424632034c6210cd2100c1fe918480cf47042038fe680c347547fe83fd237d01760bf84d508f10166074809d24050126024869700b1012601580b500ba01240019312809301240ad405d816a023cb774059816a00ac1068cd10031012602481070f61012601e885100ca134408a80e901fa15b412c83cb058200340a3403da5720f1c2af83c90b6e1e6c176403b8946026201cc3031a4100060048155007e010497080390d220004053803b007a0b8412f91ab0b6244bc58440398012055404e80b7022a00e401d803d237d00fe04e848108fe1a5c2ae80b6807b0fd4004815d0d7218341c98626807700248c0919f0d221a5c240804102064b84170825f2312174402e906a8073027401c80b70aba071c08180a680731a5cb8280a680030004004c29500123f541fa8fe0806f05d40ae850e80130a541fe84032301001601685cd00b1000e07d80e502ba000401a81f50a62079c07985650ace135c0018005001200dc4619121085a2e9499782df042e1c6caea91bc806f0024001800102ba03ec0728035003a2e948904009800a000c000815d01f6039401a81f5085e00dc00493f5225607f486440098a1603ec0b4815d0002039401a81f5085e000c0028037210a42b489585fd05f6002201bc00502ba03ec0728001006a079c26b85670aca14c40fa842f01e6011c0b4850b0f4a01c45d2932f05be025401482b7042e025caea8039217242648788069021a00da01cc0390e36427a01cc5fd00121c6c85f400980d200fa002c0030002057407d80e5006a07d4217817502d2142c002910f210e42bc8a69163174a043403485fd056e002201bd377034200ec50c40058006057407d8175003a2e94887400381ca000401a817501f6000c002914c806b011c0398417012900160238115000a02546fc8073085e222408e400583e210b2001c00102ba05d407d83d103ea10bc0018039215d000e000815d01f60f440fa842f0c1201ac0b4850b000600141ef93f503e2078c87840058576072441587b7028a043471f40038002057407d83d103ea10bc0ba81ed22c500060ae817501ca03ec0428001016a001401b803d00060fdc86182bb22c61a64349923d22ca459c0739066800700f407d817502ba000c002803700c2000402482bb1ca2393c01a90b2809300f407d817502ba000c002803700c2000475e8ebb006a453201ec037000a000405a808502ba05d40b480fb0a16) (ReplayFast.packedGroup 6 0x39405382ed00c21a5c9b386110c1a039400993f500a655b40b193cb026258ac638817d255e04dc0288141001601b2006c02b0006039401a944126d205c49a28f9902f9001e003800d000651040159369255900360038003005603940538001001a055400793670c1a184430586b902ba018434b8207247641c412f8018801f00ac00180e5014e001c006815505da011c0ae8169012a1ae4038870f07265c3c1e680970e16184c8ea80ad00ca003c16686a2801f13b4991400d8056000c00682ed008e05740b483cb0d7207941c980df0355003601580e500064ecc9b3800f001a191c30686110c1600440d8837501da00648384007800600ac07280a709560834004820f02ba05a435c860d000b189c2f3805b2a86141428e83031685000601580070082039400d80050002005c79c8f1907f63bf200bc007000a0104000820d00b24dcc00b80e5000611c400f96c702aa05d40ae801d0bf6176435486a3019e02b403484f702e100760038175000200140728003041a4dcc0538041002e54ac238801f00e205540ae86871c6e1bc40328029015a11e427b801c80531a7c8fc806900a9007e0728094803b134c0b888730d45005e001800500020834003804111120f3490185bb0b6e0554385817502e100060038041000a039400b96850002001c02080e50035005e003804101ca005c00dca170129005e003800302aa006c0b480168037001c0ae80ff01ca000c0538005000e0104970817505d20144287401981ca5bcc71b4017812e0e82003c0e50006001400480a7000e055402682ed2d0a11c4057801701861a4403280190182006c06b80f1261601dc2fd952f2b760cac05684ef2c5e0bbc02586d500d9006e00280070032030400182ed002e030c0728009014e05540269685003618343088065009a02b402e80290102057c0a5804300a2048200dc00500124d9c1764019800a0bb400380170d22019406180e500124dcc02696850bd25b1c99680cb003e017c00c802d09a602b411340198c22151a00bc00500c1001e00485d505d90016001800501ca23a2002c003000a039450b929c800b198c00193ab2dde1a8a001c11501f600140038017013a02ec09180c30006019403c93f500360074026847101825a146298019005201fcb22401d8036001c00280170176045407d8123018601e49fa808f047d006e07d800501ca005c05d808f000e04540018123018601e400e93f50035007608a812301ca0134b639685079a4f6400c4017800e001400b801d02de146c07f80e52c1d00760038005002e193495c80fb003a0f1c706803d004b02d4163401b845a015a00bc01b002e039402b8099017203ec072801b002e0344828401b818602d403c401781f603a42688007000a4a8c00e80e5022a0cd400b81bd033a055c2db852d269e10a494d8083142e0c8c11d4017822a1344074833502a64a8c9a285f3006621dc007823b06460c94480808b074e17040e74007800a03ec0038003008a005a003c003002e03ec002869d05ae001407280170d3a02ec94f8a170c1e1a64003801d01fe006c10096c901ca1a4c049841b25221a74b1480eb004a101200dc01701fe03ec002929f2402001c00e960d061a05f200bc007000a03ec072819f002e000c07f80bf0dc24bdc111401781f6000c0ad400781f6076409880e909a213fc002801d022a001c2448a0b0d6a1834412870c800f03a407d84d109fe0764002801d022a005c00380030e5a209403a856d02ae37f4a67401783b207d40ac801a800f03ec0ec813101d2134427f88a9000a007408a939b253601d40ad8017029a36b405d842926562a2c44d4005897600140af800301c6086c0478007043a037c25d86a90d4a189423a400781fe12ec002807905de0394071819f000e0c1c6498d8106ce4bdc3c28b6f11a62c92003c0ff0976038c0cf80e5000a0bbc0af81150006086c515830d2216142404780070062105401780af004d00be08a804b005e2cfc28a8b49088e16346de404b95aa06b4572403188aa038c0ad91fb1c86098c230865902ca028c066400787b60f9408a84bb0132001c0ad86a307760ee40148117040e030426b813e800f045404c8123013a0f9425d819f082a1a440e082a9299e113c12f89e500525904b0740058006039425d80e3033e045407f800700f200140aa8123018a00c422c8ae301362b52018c051005e2d0428a8b291692509c1b68654805f065450a86d5027259dc0698404800b12ec0718003006210ec1f28005038600bc06f8e52805f12ec00380e3000600c421d83e5000a070c01780e5011e012c72986910026097c6dc93cb26224f52025c4bb000e038c001803108760f9400281c3005e188c31280e5011e03fc1c08e530d22004cb288db92796442c1ab80290dda390447540058976038c001803108760f9407f800700f2188c312808f018a02440dd8555000a076c729402f8976038c001803108760f9407f800700f2188c312819f011e04540258c67009e04b401781b3018a02442aa800503b6004a017c4bb005d012e07280e30976000c018843b07ca03fc047814f0386019c025801280cf0264087805186060bec5944031800e189425d80ff00f2000c07183cf23f60034323814f005f070c0094007800612ec071811505da056c003817d029e148401780510062))) (q (ReplayFast.packedGroup 4 0x2600080e302aa001407f8b7d000f14541a08022800b000425d80e301fe046407c805704da02f2000c0010042000400286990176039400492a327e2001a004c00300020014b7786990d3a039405d809901ca0b5c8cf91f301120cca002c003000202ec002931310a20112002c001001202d400291be8013002400a8003000202ec02383cb0be60e4c0124009800203940b780eb01fe58aa002c17b233d000600180092dde01ac015800502ea000c00080092dde056c005800d1b3e2274b22400dadde198c9d586a280170124006815a801300140ba802b00c200ac002817505da00240b580010d2e003c407800b27ea014c54c83e0801f05d4004800da546002a002c0ff0009002e0728007845a06e2002c02b0006002c255802b001600240b4820f041a001c3088004800f00ac005800902ba083c072800f000e00ac07280010016083401f803b041e183431385e5004e00e2005c007000600ac072800d00164a8c01d801105da011c2af83cb012a018c2f98071250201f4110828d163900469518d9726ce1844009400b801a000c01580010016004407280a701ca011c04a807100de05540a1956d132a0d5c331812508ae0cda008c00b00560394023809500e201bc0068003014e4b7c01b800f85d20142005c02b000204ec0aa800d0006) (q (ReplayFast.packedGroup 3 0x1c5be816f04d62c42003c001000a03fc00340018012002c004800101be0b2c5724001801a00240078deb031200040718e031bd612ec06e80b702de000c08481ef266a1894152899a801f03fc572816f2c550036004800d15ca05bc1358ace801b485c408800906862732004c0090132000407f80bd001a2d2406f81871682131c00787cf127e2cfa007cad502de2dda006c0ff01322b541a7837328320d24b758abf0efa2d0458b88cd0d7e2bb409887cd06ae281c0644009800212ec07180ff02aa00240068b4915aa26942bb400d801200040718155097600345728365134a0c0c91a8b70801b0024005c3430045) (ReplayFast.packedGroup 0 0x100060394053400181ca001407f80010a2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39337 : (runProg 6 (evenMask 217) (s39337,get4 s39337 0) p39337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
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
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h24 h44 h46 h47 h60 h64 h76 h79 h80 h84 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,Z6870,(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4464,Z7844,(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1830,(R Z5297 u79 79),Z1830,Z1830⟩,⟨(R u49 Z2586 49),Z6114,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z139,Z3761,(R Z7181 u44 44),Z139⟩,⟨(R u93 Z1292 93),Z4599,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,Z5536,Z1973,Z1973⟩,⟨(R u120 Z2820 120),(R Z6400 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4007 u8 8),(R Z7556 u64 64),(R u80 Z388 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z4814 u8 8),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2184,(R Z5682 u103 103),Z2184,Z2184⟩,⟨Z3041,(R Z6576 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4325,(R Z7734 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1604 u79 79),(R Z5209 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2420 109),Z5919,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3326,Z6722,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z6952 u44 44),(R u65 Z29 65)⟩,⟨(R u24 Z1096 24),Z4495,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1853,Z5434,Z1853,Z1853⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6160,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R (R Z7277 u44 44) u64 64),(R u65 Z221 65)⟩,⟨Z1347,Z4652,Z1347,Z1347⟩,⟨Z2030,Z5567,Z2030,Z2030⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6434,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4028 u8 8),(R Z7598 u44 44),(R u14 Z476 14)⟩,⟨(R u93 Z1486 93),(R Z4832 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2230,(R Z5717 u103 103),Z2230,Z2230⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6608,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4362,Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5227 u79 79) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2479 80),Z5992,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3382,Z6795,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z6994 u44 44),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z4526,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1869,Z5462,Z1869,Z1869⟩,⟨Z2742,Z6218,Z2742,Z2742⟩⟩,⟨⟨Z283,Z3879,(R Z7381 u44 44),Z283⟩,⟨Z1376,Z4703,Z1376,Z1376⟩,⟨(R u120 Z2076 120),Z5601,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u60 Z2947 60),Z6512,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z531,(R Z4202 u79 79),Z7689,Z531⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4852 u8 8),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u76 Z2277 76),Z5742,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3206,(R Z6644 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R Z931 u84 84),(R Z4390 u103 103),(R Z7786 u64 64),(R Z931 u84 84)⟩,⟨Z1755,(R Z5247 u79 79),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6022,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,Z6829,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,Z7096,(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),Z4551,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1940,Z5494,Z1940,Z1940⟩,⟨(R u120 Z2775 120),Z6359,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z320,(R (R Z3984 u8 8) u79 79),Z7520,Z320⟩,⟨Z1406,(R (R Z4779 u8 8) u79 79),Z1406,Z1406⟩,⟨Z2146,Z5645,Z2146,Z2146⟩,⟨(R Z2995 u124 124),Z6546,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),(R Z4232 u79 79),(R Z7711 u64 64),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1554 29),(R Z4875 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z5809,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3293,Z6678,Z3293,Z3293⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4427,(R Z7816 u64 64),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1791,(R Z5268 u79 79),Z1791,Z1791⟩,⟨(R u49 Z2531 49),Z6064,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3521,(R Z6849 u44 44),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,Z6875,(R u1 Z15 1)⟩,⟨Z1042,Z4469,Z1042,Z1042⟩,⟨(R Z1839 u44 44),(R Z5306 u79 79),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2591 49),Z6128,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z174,Z3765,Z7245,Z174⟩,⟨Z1310,Z4603,Z1310,Z1310⟩,⟨Z1978,Z5542,Z1978,Z1978⟩,⟨(R Z2839 u103 103),Z6412,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4013 u8 8),(R Z7565 u64 64),(R u80 Z397 80)⟩,⟨(R u76 Z1445 76),(R (R Z4818 u8 8) u103 103),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2188,Z5693,Z2188,Z2188⟩,⟨Z3045,Z6584,Z3045,Z3045⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4333,(R Z7741 u44 44),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u80 Z1642 80),(R Z5213 u79 79),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),Z5958,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3333,Z6734,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z6956,(R u65 Z34 65)⟩,⟨(R u24 Z1107 24),Z4508,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,Z5441,Z1857,Z1857⟩,⟨Z2681,Z6182,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z3859,Z7318,(R u65 Z233 65)⟩,⟨Z1353,Z4667,Z1353,Z1353⟩,⟨Z2041,Z5579,Z2041,Z2041⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6444,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4041 u8 8),(R Z7611 u64 64),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),(R Z4838 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6615,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4366,(R Z7767 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,(R Z5233 u79 79),Z1725,Z1725⟩,⟨(R u49 Z2490 49),Z6000,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3412,Z6801,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R Z7015 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1149 24),Z4530,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1885 45),(R Z5473 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2754,Z6252,Z2754,Z2754⟩⟩,⟨⟨Z292,Z3883,(R Z7494 u44 44),Z292⟩,⟨Z1383,Z4730,Z1383,Z1383⟩,⟨(R u45 Z2089 45),Z5607,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2962 60),Z6520,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4207 u79 79),(R Z7696 u64 64),(R u76 Z542 76)⟩,⟨(R u29 Z1507 29),(R Z4858 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u76 Z2286 76),(R Z5753 u103 103),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3211,(R (R Z6652 u44 44) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z936,Z4401,(R Z7796 u64 64),Z936⟩,⟨Z1760,(R Z5251 u79 79),Z1760,Z1760⟩,⟨(R u113 Z2515 113),(R Z6028 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,Z6833,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R Z7127 u64 64),(R u1 Z103 1)⟩,⟨(R u24 Z1203 24),(R Z4557 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1948 u46 46),Z5516,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2779,Z6368,Z2779,Z2779⟩⟩,⟨⟨Z329,(R Z3992 u8 8),Z7533,Z329⟩,⟨Z1410,(R Z4800 u8 8),Z1410,Z1410⟩,⟨(R Z2161 u46 46),Z5654,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,Z6554,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4247 u79 79),(R Z7715 u44 44),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1564 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),(R Z5826 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,(R Z6686 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R Z4440 u103 103),(R Z7820 u44 44),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1812 u103 103),(R Z5275 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R Z6074 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,(R Z6856 u44 44),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z6883 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4476,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z5420,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6136,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3810,Z7257,(R u76 Z182 76)⟩,⟨Z1327,(R Z4624 u103 103),Z1327,Z1327⟩,⟨Z1989,Z5550,Z1989,Z1989⟩,⟨(R u120 Z2871 120),Z6420,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4018 u8 8) u103 103),Z7582,(R u1 Z415 1)⟩,⟨(R u29 Z1469 29),(R Z4824 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2210 u44 44) u47 47),Z5707,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R Z3049 u124 124),Z6596,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4340 u103 103),Z7746,(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1654 u88 88),(R Z5217 u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u80 Z2468 80),Z5968,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3341,Z6754,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,Z6982,(R u1 Z38 1)⟩,⟨Z1120,Z4515,Z1120,Z1120⟩,⟨Z1861,Z5449,Z1861,Z1861⟩,⟨(R u49 Z2693 49),Z6202,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3866,(R Z7355 u44 44),(R u14 Z255 14)⟩,⟨Z1357,Z4675,Z1357,Z1357⟩,⟨Z2067,Z5588,Z2067,Z2067⟩,⟨(R u49 Z2908 49),Z6496,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4047 u8 8),(R (R Z7617 u44 44) u64 64),(R u76 Z501 76)⟩,⟨(R u93 Z1494 93),(R Z4842 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2239,(R Z5727 u103 103),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6624,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z883,Z4374,Z7773,Z883⟩,⟨Z1735,(R Z5237 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2495 49),Z6006,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3420,Z6808,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R (R Z7021 u44 44) u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z1158 24),Z4535,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1917 109),Z5479,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2764 120),(R Z6268 u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z297 u78 78),Z3918,(R Z7500 u64 64),(R Z297 u78 78)⟩,⟨Z1391,(R (R Z4771 u8 8) u79 79),Z1391,Z1391⟩,⟨(R u109 Z2110 109),Z5618,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,(R Z6532 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z554,(R Z4211 u79 79),Z7702,Z554⟩,⟨(R u93 Z1527 93),(R Z4863 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),(R Z5762 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3237 u47 47),Z6660,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z980,Z4414,(R Z7800 u44 44),Z980⟩,⟨Z1765,(R Z5258 u79 79),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,Z6839,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7145 u44 44),(R u65 Z117 65)⟩,⟨Z1254,Z4572,Z1254,Z1254⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨Z2801,Z6379,Z2801,Z2801⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z3998 u8 8),(R Z7546 u44 44),(R (R Z350 u79 79) u103 103)⟩,⟨Z1414,(R Z4804 u8 8),Z1414,Z1414⟩,⟨Z2176,Z5658,Z2176,Z2176⟩,⟨(R u60 Z3005 60),Z6564,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4252 u79 79),Z7720,(R u76 Z606 76)⟩,⟨(R u29 Z1568 29),(R Z4888 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z5838,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3313 u124 124),Z6696,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u20 Z998 20),Z4446,(R Z7825 u44 44),(R u20 Z998 20)⟩,⟨(R Z1817 u103 103),(R Z5280 u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),Z6084,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,Z6861,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z6910 u44 44),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4490,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1849,Z5426,Z1849,Z1849⟩,⟨(R u113 Z2615 113),Z6148,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R Z7272 u44 44),(R u1 Z195 1)⟩,⟨Z1333,(R Z4644 u103 103),Z1333,Z1333⟩,⟨(R Z1998 u47 47),(R Z5559 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2878 120),Z6426,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z455,(R Z4023 u8 8),(R Z7587 u64 64),Z455⟩,⟨(R u29 Z1477 29),(R Z4828 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z5711,Z2223,Z2223⟩,⟨(R u60 Z3061 60),(R Z6602 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4350,(R Z7750 u44 44),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5223 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),Z5980,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3372,Z6770,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z6987,(R u1 Z42 1)⟩,⟨Z1141,Z4519,Z1141,Z1141⟩,⟨Z1865,(R Z5456 u103 103),Z1865,Z1865⟩,⟨(R u113 Z2714 113),Z6210,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3875,(R Z7377 u44 44),(R u14 Z267 14)⟩,⟨Z1363,Z4688,Z1363,Z1363⟩,⟨(R u120 Z2072 120),Z5597,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2933 113),Z6504,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,(R Z4197 u79 79),Z7625,Z524⟩,⟨(R u93 Z1498 93),(R Z4848 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2270,Z5736,Z2270,Z2270⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6630 u44 44),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z927,Z4380,(R Z7777 u44 44),Z927⟩,⟨Z1750,(R Z5241 u79 79),Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6014,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z6812,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,(R Z7046 u44 44),(R u1 Z89 1)⟩,⟨Z1193,Z4547,Z1193,Z1193⟩,⟨Z1931,(R Z5483 u103 103),Z1931,Z1931⟩,⟨(R u120 Z2771 120),Z6280,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z314,Z3946,(R Z7515 u44 44),Z314⟩,⟨Z1400,(R (R Z4775 u8 8) u79 79),Z1400,Z1400⟩,⟨(R u109 Z2122 109),(R Z5627 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z6540,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4224 u79 79) u103 103),Z7706,(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),(R Z4869 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2317 109),Z5788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,Z6668,Z3260,Z3260⟩⟩,⟨⟨(R Z984 u84 84),Z4422,(R Z7807 u64 64),(R Z984 u84 84)⟩,⟨Z1786,(R Z5262 u79 79),Z1786,Z1786⟩,⟨(R u49 Z2527 49),Z6052,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3501,Z6843,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R Z7157 u44 44) u64 64),(R u65 Z127 65)⟩,⟨Z1278,Z4588,Z1278,Z1278⟩,⟨Z1968,Z5532,Z1968,Z1968⟩,⟨(R Z2810 u56 56),Z6392,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4002 u8 8),(R Z7550 u44 44),(R u80 Z381 80)⟩,⟨(R u60 Z1420 60),(R Z4808 u8 8),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2180,Z5667,Z2180,Z2180⟩,⟨Z3016,Z6570,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4318,(R Z7729 u64 64),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1583 93),(R Z4896 u8 8),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2363 109),Z5855,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,(R Z6712 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z4451,(R (R Z7832 u44 44) u64 64),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1822,(R (R Z5290 u79 79) u103 103),Z1822,Z1822⟩,⟨Z2574,Z6092,Z2574,Z2574⟩,⟨Z3566,(R Z6866 u44 44),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z6871,(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4466,(R Z7848 u64 64),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1831,(R Z5298 u79 79),Z1831,Z1831⟩,⟨(R u49 Z2587 49),Z6118,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z141,Z3762,(R Z7208 u44 44),Z141⟩,⟨(R u93 Z1293 93),Z4600,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z5537,Z1974,Z1974⟩,⟨(R u120 Z2822 120),Z6406,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4008 u8 8),Z7557,(R u80 Z390 80)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z4815 u8 8),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2185,(R Z5685 u103 103),Z2185,Z2185⟩,⟨Z3042,Z6578,Z3042,Z3042⟩⟩,⟨⟨(R u14 Z688 14),Z4326,Z7735,(R u14 Z688 14)⟩,⟨Z1606,(R Z5210 u79 79),Z1606,Z1606⟩,⟨(R (R Z2433 u79 79) u103 103),Z5939,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3327,(R Z6724 u44 44),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,Z6953,(R u65 Z30 65)⟩,⟨(R u24 Z1098 24),Z4496,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1854,(R Z5435 u103 103),Z1854,Z1854⟩,⟨(R u120 Z2660 120),Z6164,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7285,(R u65 Z226 65)⟩,⟨Z1348,Z4655,Z1348,Z1348⟩,⟨Z2031,Z5570,Z2031,Z2031⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6436,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4029 u8 8),(R Z7604 u64 64),(R u14 Z477 14)⟩,⟨(R u93 Z1487 93),(R Z4833 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2231,Z5718,Z2231,Z2231⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6610,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4363,Z7757,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5228 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2480 80),Z5994,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3384,Z6798,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,(R Z7000 u64 64),(R u65 Z63 65)⟩,⟨Z1146,Z4527,Z1146,Z1146⟩,⟨Z1870,Z5463,Z1870,Z1870⟩,⟨Z2744,Z6224,Z2744,Z2744⟩⟩,⟨⟨Z285,Z3880,(R (R Z7382 u44 44) u64 64),Z285⟩,⟨Z1380,Z4704,Z1380,Z1380⟩,⟨(R Z2078 u103 103),Z5602,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u60 Z2957 60),Z6514,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4203 u79 79),(R Z7690 u44 44),(R Z533 u12 12)⟩,⟨(R u29 Z1504 29),(R Z4853 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,Z5745,Z2279,Z2279⟩,⟨Z3207,(R Z6648 u44 44),Z3207,Z3207⟩⟩,⟨⟨(R Z932 u84 84),(R Z4392 u103 103),Z7789,(R Z932 u84 84)⟩,⟨Z1756,(R Z5248 u79 79),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6024,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z6830,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7100 u44 44),(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),Z4552,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5501,Z1943,Z1943⟩,⟨(R u120 Z2776 120),Z6360,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z3989 u8 8),(R Z7521 u64 64),(R Z321 u8 8)⟩,⟨Z1407,(R (R Z4782 u8 8) u79 79),Z1407,Z1407⟩,⟨Z2156,Z5646,Z2156,Z2156⟩,⟨(R Z2996 u124 124),Z6548,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4235 u79 79),(R Z7712 u44 44),(R u76 Z599 76)⟩,⟨(R u29 Z1555 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z5810,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3294,Z6680,Z3294,Z3294⟩⟩,⟨⟨(R u20 Z991 20),Z4428,(R Z7817 u64 64),(R u20 Z991 20)⟩,⟨Z1799,(R (R Z5269 u79 79) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2532 49),Z6066,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3527,Z6850,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z6876,(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z4470,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1840 u44 44),(R Z5312 u79 79),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),Z6130,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3767,Z7248,(R u76 Z176 76)⟩,⟨Z1321,Z4604,Z1321,Z1321⟩,⟨Z1983,(R Z5543 u103 103),Z1983,Z1983⟩,⟨(R u120 Z2867 120),Z6414,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4015 u8 8),Z7578,(R Z402 u88 88)⟩,⟨(R u76 Z1451 76),(R Z4819 u8 8),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨(R Z3046 u124 124),Z6588,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4334,Z7742,(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u80 Z1644 80),(R (R Z5214 u79 79) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z5960,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3335,Z6735,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z6958 u64 64),Z35⟩,⟨(R u24 Z1108 24),Z4510,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1858,Z5442,Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6184,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,Z7323,(R u65 Z239 65)⟩,⟨Z1354,Z4668,Z1354,Z1354⟩,⟨(R Z2051 u56 56),Z5580,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2893,(R Z6446 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z489 76),(R Z4042 u8 8),(R Z7612 u44 44),(R u76 Z489 76)⟩,⟨(R u93 Z1491 93),(R Z4839 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2236,Z5724,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6616,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4368,(R Z7769 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,(R Z5234 u79 79),Z1729,Z1729⟩,⟨(R u49 Z2491 49),(R Z6002 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3413,Z6803,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R Z7016 u44 44),(R u65 Z67 65)⟩,⟨(R u24 Z1152 24),Z4531,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1894,Z5474,Z1894,Z1894⟩,⟨(R Z2757 u56 56),Z6258,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),Z3884,Z7495,(R Z294 u78 78)⟩,⟨Z1384,Z4732,Z1384,Z1384⟩,⟨(R u45 Z2090 45),Z5608,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2963,Z6524,Z2963,Z2963⟩⟩,⟨⟨(R u76 Z546 76),(R Z4208 u79 79),Z7697,(R u76 Z546 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4859 u8 8),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2289 u124 124),Z5754,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6654,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4403,(R Z7797 u44 44),(R u20 Z941 20)⟩,⟨Z1761,(R Z5253 u79 79),Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6030,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,Z6834,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7130 u44 44),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z4560 u103 103),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R Z1949 u46 46),Z5521,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2780,(R Z6374 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z332,(R Z3994 u8 8),Z7534,Z332⟩,⟨Z1411,(R Z4801 u8 8),Z1411,Z1411⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5655 u103 103),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u60 Z3000 60),Z6556,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4248 u79 79),(R Z7716 u44 44),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1565 29),(R (R Z4882 u8 8) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),(R Z5830 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3304 120),(R Z6688 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4442,(R Z7821 u44 44),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1813 u103 103),(R Z5276 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),Z6078,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3551,Z6857,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,Z6907,(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R Z4484 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1846,Z5422,Z1846,Z1846⟩,⟨(R u113 Z2612 113),Z6138,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3811,(R Z7258 u44 44),(R u76 Z185 76)⟩,⟨Z1328,(R Z4628 u103 103),Z1328,Z1328⟩,⟨Z1990,(R Z5551 u103 103),Z1990,Z1990⟩,⟨(R u120 Z2872 120),(R Z6422 u44 44),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4019 u8 8) u103 103),Z7583,(R u1 Z420 1)⟩,⟨(R u29 Z1472 29),(R Z4825 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5708,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R Z3050 u124 124),(R Z6598 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z4347,(R Z7747 u64 64),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1659,(R Z5220 u79 79),Z1659,Z1659⟩,⟨(R u80 Z2470 80),Z5974,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3351,Z6755,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,Z6983,(R u1 Z39 1)⟩,⟨Z1128,Z4516,Z1128,Z1128⟩,⟨Z1862,Z5453,Z1862,Z1862⟩,⟨(R u49 Z2694 49),Z6204,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3868,(R Z7363 u44 44),(R u14 Z256 14)⟩,⟨Z1358,Z4676,Z1358,Z1358⟩,⟨(R u120 Z2068 120),(R Z5590 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2916,Z6498,Z2916,Z2916⟩⟩,⟨⟨Z505,(R Z4193 u79 79),Z7618,Z505⟩,⟨(R u93 Z1495 93),(R Z4843 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2240,(R Z5730 u103 103),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6626 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z894 20),Z4376,Z7774,(R u20 Z894 20)⟩,⟨Z1736,(R Z5238 u79 79),Z1736,Z1736⟩,⟨(R u49 Z2498 49),Z6008,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3422,Z6809,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3699,(R Z7026 u64 64),(R u65 Z71 65)⟩,⟨Z1167,Z4536,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5480,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,Z6270,Z2768,Z2768⟩⟩,⟨⟨(R Z298 u78 78),Z3923,Z7512,(R Z298 u78 78)⟩,⟨Z1394,(R (R Z4772 u8 8) u79 79),Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z5620,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,Z6534,Z2982,Z2982⟩⟩,⟨⟨Z558,(R Z4212 u79 79),Z7703,Z558⟩,⟨(R u93 Z1528 93),(R Z4866 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),(R Z5766 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,Z6662,Z3242,Z3242⟩⟩,⟨⟨Z981,Z4416,(R Z7801 u44 44),Z981⟩,⟨Z1770,(R Z5259 u79 79),Z1770,Z1770⟩,⟨Z2522,Z6046,Z2522,Z2522⟩,⟨Z3489,Z6840,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R Z7152 u44 44),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z4583,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z5527,Z1962,Z1962⟩,⟨Z2803,Z6382,Z2803,Z2803⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z3999 u8 8),(R Z7547 u44 44),(R (R Z351 u79 79) u103 103)⟩,⟨(R u20 Z1415 20),(R (R Z4805 u8 8) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2177,Z5661,Z2177,Z2177⟩,⟨(R u60 Z3006 60),(R Z6566 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4314,(R Z7722 u64 64),(R u76 Z607 76)⟩,⟨(R u29 Z1569 29),(R Z4889 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z5845,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R Z6700 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z999 20),Z4447,(R (R Z7826 u44 44) u64 64),(R u20 Z999 20)⟩,⟨Z1818,(R Z5283 u79 79),Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6086,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3560,(R Z6862 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z6925 u44 44),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),Z4491,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z5431,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6150,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R Z7273 u44 44),(R u1 Z200 1)⟩,⟨Z1335,(R Z4647 u103 103),Z1335,Z1335⟩,⟨(R Z1999 u47 47),(R Z5560 u103 103),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u120 Z2880 120),Z6428,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z459,(R Z4024 u8 8),Z7589,Z459⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4829 u8 8),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2224,Z5712,Z2224,Z2224⟩,⟨(R u60 Z3067 60),(R Z6603 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4351,(R Z7751 u44 44),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5224 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u80 Z2476 80),Z5986,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3373,(R Z6772 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,Z6989,(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),Z4520,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1866,Z5457,Z1866,Z1866⟩,⟨(R u113 Z2719 113),Z6212,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3876,(R Z7378 u44 44),(R Z270 u8 8)⟩,⟨Z1368,Z4690,Z1368,Z1368⟩,⟨(R u120 Z2073 120),Z5598,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2934 113),(R Z6506 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,(R Z4198 u79 79),(R Z7629 u64 64),Z525⟩,⟨(R u93 Z1499 93),(R Z4849 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u76 Z2272 76),Z5737,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3183 u46 46),(R Z6632 u44 44),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z928,Z4382,(R Z7778 u44 44),Z928⟩,⟨Z1751,(R Z5242 u79 79),Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6016,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z6813,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,Z7082,(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),Z4548,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1934,(R Z5486 u103 103),Z1934,Z1934⟩,⟨(R u120 Z2772 120),Z6350,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z315,Z3954,Z7516,Z315⟩,⟨Z1401,(R (R (R Z4776 u8 8) u79 79) u103 103),Z1401,Z1401⟩,⟨Z2133,(R Z5630 u103 103),Z2133,Z2133⟩,⟨Z2992,(R Z6542 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z594 76),(R Z4226 u79 79),Z7707,(R u76 Z594 76)⟩,⟨(R u93 Z1535 93),(R Z4870 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),(R Z5791 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,(R Z6672 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z985 u84 84),Z4424,Z7810,(R Z985 u84 84)⟩,⟨Z1787,(R Z5263 u79 79),Z1787,Z1787⟩,⟨(R u49 Z2528 49),Z6058,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3503,Z6846,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R Z7162 u64 64),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z4590 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z5533,Z1969,Z1969⟩,⟨(R u120 Z2815 120),Z6394,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z383,(R Z4003 u8 8),(R (R Z7551 u44 44) u64 64),Z383⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z4811 u8 8),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2181,Z5670,Z2181,Z2181⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z611 76),Z4320,(R Z7731 u64 64),(R u76 Z611 76)⟩,⟨(R u93 Z1590 93),(R Z4897 u8 8),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2381 u78 78),Z5856,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3321,Z6717,Z3321,Z3321⟩⟩,⟨⟨(R u20 Z1003 20),Z4452,Z7835,(R u20 Z1003 20)⟩,⟨Z1824,(R (R Z5291 u79 79) u103 103),Z1824,Z1824⟩,⟨Z2575,Z6096,Z2575,Z2575⟩,⟨Z3569,(R Z6867 u44 44),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z6872,(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4467,(R Z7852 u64 64),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1834,(R Z5301 u79 79),Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6120,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3763,(R Z7220 u44 44),(R (R Z163 u8 8) u12 12)⟩,⟨Z1304,Z4601,Z1304,Z1304⟩,⟨Z1975,Z5540,Z1975,Z1975⟩,⟨Z2828,Z6408,Z2828,Z2828⟩⟩,⟨⟨Z392,(R Z4011 u8 8),Z7558,Z392⟩,⟨Z1440,(R Z4816 u8 8),Z1440,Z1440⟩,⟨Z2186,Z5688,Z2186,Z2186⟩,⟨Z3043,Z6580,Z3043,Z3043⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4328,Z7739,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5211 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,Z5954,Z2435,Z2435⟩,⟨Z3328,Z6725,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z6954,(R u65 Z31 65)⟩,⟨(R u24 Z1099 24),Z4505,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1855,Z5436,Z1855,Z1855⟩,⟨(R u120 Z2666 120),(R Z6168 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3833,(R Z7291 u64 64),(R u65 Z227 65)⟩,⟨Z1350,Z4656,Z1350,Z1350⟩,⟨Z2032,Z5572,Z2032,Z2032⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6438,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4031 u8 8),(R Z7605 u44 44),(R u14 Z478 14)⟩,⟨(R u93 Z1488 93),(R Z4836 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2232,Z5719,Z2232,Z2232⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6612,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4364,(R Z7758 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5229 u79 79),Z1712,Z1712⟩,⟨(R u80 Z2481 80),Z5996,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3385,(R Z6799 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R Z7002 u44 44),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),Z4528,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,Z5464,Z1871,Z1871⟩,⟨Z2751,Z6238,Z2751,Z2751⟩⟩,⟨⟨Z286,Z3881,Z7490,Z286⟩,⟨Z1381,Z4707,Z1381,Z1381⟩,⟨Z2083,Z5603,Z2083,Z2083⟩,⟨(R u60 Z2958 60),Z6516,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4204 u79 79),Z7691,(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),(R Z4854 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u76 Z2281 76),Z5746,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3208,(R (R Z6650 u44 44) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z933 u84 84),Z4396,(R Z7790 u64 64),(R Z933 u84 84)⟩,⟨Z1757,(R Z5249 u79 79),Z1757,Z1757⟩,⟨(R u113 Z2513 113),(R Z6026 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z6831,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z7106 u64 64),(R u1 Z101 1)⟩,⟨Z1200,Z4553,Z1200,Z1200⟩,⟨(R Z1945 u46 46),Z5502,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2777,Z6362,Z2777,Z2777⟩⟩,⟨⟨(R Z323 u8 8),(R Z3990 u8 8),(R Z7524 u44 44),(R Z323 u8 8)⟩,⟨Z1408,(R (R Z4783 u8 8) u79 79),Z1408,Z1408⟩,⟨(R (R Z2157 u44 44) u46 46),Z5652,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2997,Z6550,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z600 76),(R Z4236 u79 79),(R Z7713 u44 44),(R u76 Z600 76)⟩,⟨(R u29 Z1556 29),(R (R Z4877 u8 8) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),(R Z5818 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3298 120),Z6682,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u20 Z992 20),Z4432,(R Z7818 u44 44),(R u20 Z992 20)⟩,⟨Z1800,(R Z5270 u79 79),Z1800,Z1800⟩,⟨(R u113 Z2549 113),Z6070,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,Z6854,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3596,(R Z6877 u64 64),(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),Z4471,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1842 u44 44),Z5418,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3773,Z7249,(R u76 Z178 76)⟩,⟨Z1322,Z4616,Z1322,Z1322⟩,⟨Z1984,Z5544,Z1984,Z1984⟩,⟨(R u120 Z2868 120),Z6416,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4016 u8 8),Z7580,(R u1 Z408 1)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z4820 u8 8),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2205,Z5700,Z2205,Z2205⟩,⟨(R Z3047 u124 124),Z6590,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z741,Z4336,Z7743,Z741⟩,⟨(R u80 Z1648 80),(R Z5215 u79 79),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5962,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3337,Z6742,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z6965,(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),Z4511,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1859,Z5443,Z1859,Z1859⟩,⟨(R u49 Z2687 49),Z6192,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z244,Z3861,(R Z7325 u44 44),Z244⟩,⟨Z1355,Z4671,Z1355,Z1355⟩,⟨(R (R Z2053 u8 8) u56 56),Z5586,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6448 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4043 u8 8),(R Z7613 u44 44),(R u76 Z499 76)⟩,⟨(R u93 Z1492 93),(R Z4840 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2237,(R Z5725 u103 103),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6618,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4372,Z7770,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,(R Z5235 u79 79),Z1730,Z1730⟩,⟨(R u49 Z2492 49),(R Z6003 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R Z6805 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R Z7017 u44 44),(R u65 Z68 65)⟩,⟨(R u24 Z1154 24),Z4532,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1905 109),Z5475,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2762 120),Z6260,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z295 u78 78),Z3885,Z7496,(R Z295 u78 78)⟩,⟨Z1385,(R (R Z4769 u8 8) u79 79),Z1385,Z1385⟩,⟨(R u45 Z2096 45),(R Z5609 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2965,Z6528,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z547 76),(R Z4209 u79 79),(R Z7698 u44 44),(R u76 Z547 76)⟩,⟨(R u29 Z1509 29),(R (R Z4860 u8 8) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2309 45),Z5760,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6656,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z962,Z4404,(R Z7798 u44 44),Z962⟩,⟨Z1762,(R Z5256 u79 79),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6032,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,Z6837,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7138 u44 44),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4564,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1951,(R Z5524 u103 103),Z1951,Z1951⟩,⟨Z2785,(R Z6376 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R Z347 u79 79),(R Z3995 u8 8),(R Z7538 u64 64),(R Z347 u79 79)⟩,⟨Z1412,(R Z4802 u8 8),Z1412,Z1412⟩,⟨Z2170,Z5656,Z2170,Z2170⟩,⟨(R u60 Z3002 60),Z6558,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z4250 u79 79),(R (R Z7717 u44 44) u64 64),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u29 Z1566 29),(R Z4884 u8 8),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2328 109),(R Z5831 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3305 120),Z6690,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4443,(R (R Z7822 u44 44) u64 64),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1814 u103 103),(R (R Z5277 u79 79) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),Z6080,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,Z6858,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,Z6908,(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4487,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5423 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6140,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3813,(R Z7265 u44 44),(R Z190 u84 84)⟩,⟨Z1329,(R Z4631 u103 103),Z1329,Z1329⟩,⟨Z1993,Z5553,Z1993,Z1993⟩,⟨(R u120 Z2874 120),(R Z6423 u44 44),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4020 u8 8) u103 103),Z7585,(R u1 Z421 1)⟩,⟨(R u29 Z1473 29),(R Z4826 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5709 u103 103),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u60 Z3054 60),(R Z6599 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z4348,(R Z7748 u44 44),(R (R Z750 u13 13) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5221 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2471 80),Z5976,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3352,Z6756,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z6984,(R u1 Z40 1)⟩,⟨Z1139,Z4517,Z1139,Z1139⟩,⟨Z1863,Z5454,Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R Z6206 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3873,(R Z7370 u44 44),(R u14 Z264 14)⟩,⟨Z1359,Z4686,Z1359,Z1359⟩,⟨Z2069,Z5593,Z2069,Z2069⟩,⟨(R u113 Z2921 113),Z6500,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4194 u79 79),Z7620,(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),(R Z4844 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,(R Z5731 u103 103),Z2241,Z2241⟩,⟨Z3158,(R Z6627 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z908,Z4377,(R Z7775 u64 64),Z908⟩,⟨Z1737,(R (R Z5239 u79 79) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6010,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3424,Z6810,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z87,Z3703,Z7029,Z87⟩,⟨Z1186,Z4545,Z1186,Z1186⟩,⟨Z1924,(R Z5481 u103 103),Z1924,Z1924⟩,⟨Z2769,Z6274,Z2769,Z2769⟩⟩,⟨⟨(R Z299 u78 78),Z3934,Z7513,(R Z299 u78 78)⟩,⟨Z1395,(R (R Z4773 u8 8) u79 79),Z1395,Z1395⟩,⟨(R u109 Z2116 109),Z5623,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z6536,Z2989,Z2989⟩⟩,⟨⟨(R Z564 u79 79),(R Z4216 u79 79),(R Z7704 u64 64),(R Z564 u79 79)⟩,⟨(R u93 Z1530 93),(R Z4867 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2315 109),(R Z5767 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z6664,Z3258,Z3258⟩⟩,⟨⟨Z982,Z4418,(R (R Z7802 u44 44) u64 64),Z982⟩,⟨Z1782,(R (R Z5260 u79 79) u103 103),Z1782,Z1782⟩,⟨(R u49 Z2523 49),Z6048,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R Z6841 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R Z7153 u44 44),(R u65 Z125 65)⟩,⟨(R u29 Z1260 29),Z4584,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1963,Z5530,Z1963,Z1963⟩,⟨Z2804,Z6384,Z2804,Z2804⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4000 u8 8),(R Z7548 u44 44),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1417 60),(R Z4806 u8 8),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2178,Z5662,Z2178,Z2178⟩,⟨(R u60 Z3009 60),(R Z6567 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4316,Z7725,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1580 93),(R Z4892 u8 8),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z5846,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z6704,Z3318,Z3318⟩⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),Z4449,(R Z7830 u44 44),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1819,(R Z5284 u79 79),Z1819,Z1819⟩,⟨(R u113 Z2557 113),Z6088,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3563,(R Z6863 u44 44),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z6946,(R u65 Z27 65)⟩,⟨Z1091,Z4492,Z1091,Z1091⟩,⟨Z1851,Z5432,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z7274 u44 44),(R u1 Z201 1)⟩,⟨Z1341,(R Z4648 u103 103),Z1341,Z1341⟩,⟨(R Z2001 u47 47),(R Z5561 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2883 120),Z6430,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4025 u8 8),(R Z7590 u44 44),(R u14 Z465 14)⟩,⟨(R u93 Z1484 93),(R (R Z4830 u8 8) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2225,Z5715,Z2225,Z2225⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6604 u44 44),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4352,(R Z7752 u44 44),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5225 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2477 80),Z5988,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3375,Z6773,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z6990,(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),(R Z4521 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,Z5458,Z1867,Z1867⟩,⟨Z2731,Z6214,Z2731,Z2731⟩⟩,⟨⟨Z276,Z3877,(R Z7379 u44 44),Z276⟩,⟨Z1369,Z4691,Z1369,Z1369⟩,⟨Z2074,Z5599,Z2074,Z2074⟩,⟨Z2942,(R Z6508 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z529,(R Z4199 u79 79),(R Z7631 u64 64),Z529⟩,⟨(R u29 Z1501 29),(R Z4850 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,Z5738,Z2273,Z2273⟩,⟨Z3195,(R Z6634 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z929,Z4386,(R Z7779 u44 44),Z929⟩,⟨Z1752,(R Z5245 u79 79),Z1752,Z1752⟩,⟨(R u113 Z2509 113),Z6018,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z6815,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7088 u44 44),(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),Z4549,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1936,(R Z5487 u103 103),Z1936,Z1936⟩,⟨(R u120 Z2773 120),Z6352,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z317,(R (R Z3982 u8 8) u79 79),Z7517,Z317⟩,⟨Z1403,(R (R Z4777 u8 8) u79 79),Z1403,Z1403⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R Z2993 u124 124),(R Z6543 u44 44),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4228 u79 79),Z7708,(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1552 u78 78),(R Z4871 u8 8),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2319 109),Z5797,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z6674,Z3263,Z3263⟩⟩,⟨⟨(R Z986 u84 84),Z4425,(R Z7811 u64 64),(R Z986 u84 84)⟩,⟨Z1788,(R Z5266 u79 79),Z1788,Z1788⟩,⟨(R u49 Z2529 49),Z6060,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,(R Z6847 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,Z7165,(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R Z4592 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,(R Z5534 u103 103),Z1971,Z1971⟩,⟨(R u120 Z2817 120),(R Z6398 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4005 u8 8),Z7552,(R u80 Z384 80)⟩,⟨(R u20 Z1424 20),(R Z4812 u8 8),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2182,Z5671,Z2182,Z2182⟩,⟨Z3037,(R Z6574 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z615 76),Z4322,(R Z7732 u64 64),(R u76 Z615 76)⟩,⟨(R u93 Z1592 93),(R Z4903 u8 8),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z5868,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,Z6718,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z1004 20),Z4462,(R Z7841 u64 64),(R u20 Z1004 20)⟩,⟨Z1825,(R Z5293 u79 79),Z1825,Z1825⟩,⟨(R u49 Z2578 49),(R Z6100 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3570,(R (R Z6868 u44 44) u64 64),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3591,(R Z6873 u64 64),(R u1 Z8 1)⟩,⟨(R u20 Z1009 20),Z4468,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1837,(R Z5305 u79 79),Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6126,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3764,(R Z7241 u44 44),(R u76 Z172 76)⟩,⟨Z1307,Z4602,Z1307,Z1307⟩,⟨Z1976,Z5541,Z1976,Z1976⟩,⟨Z2831,Z6410,Z2831,Z2831⟩⟩,⟨⟨(R u80 Z394 80),(R Z4012 u8 8),Z7559,(R u80 Z394 80)⟩,⟨(R u76 Z1442 76),(R Z4817 u8 8),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2187,Z5691,Z2187,Z2187⟩,⟨Z3044,Z6582,Z3044,Z3044⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4332,(R Z7740 u64 64),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u80 Z1638 80),(R Z5212 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),Z5956,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3331,(R Z6730 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z6955,(R u65 Z32 65)⟩,⟨Z1105,Z4507,Z1105,Z1105⟩,⟨Z1856,Z5438,Z1856,Z1856⟩,⟨(R (R Z2678 u84 84) u124 124),Z6180,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,(R Z7313 u44 44),(R u65 Z232 65)⟩,⟨Z1352,Z4666,Z1352,Z1352⟩,⟨Z2035,Z5575,Z2035,Z2035⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6440,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4032 u8 8),Z7606,(R Z483 u12 12)⟩,⟨(R u93 Z1489 93),(R Z4837 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2233,Z5720,Z2233,Z2233⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6614,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4365,(R Z7762 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5230 u79 79),Z1723,Z1723⟩,⟨Z2482,Z5998,Z2482,Z2482⟩,⟨Z3390,Z6800,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7009 u44 44),(R u65 Z65 65)⟩,⟨Z1148,Z4529,Z1148,Z1148⟩,⟨(R u45 Z1873 45),(R Z5465 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2753,Z6244,Z2753,Z2753⟩⟩,⟨⟨Z289,Z3882,Z7492,Z289⟩,⟨Z1382,Z4708,Z1382,Z1382⟩,⟨(R u45 Z2084 45),Z5606,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2959 60),Z6518,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4206 u79 79),Z7692,(R u76 Z541 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4857 u8 8),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u76 Z2283 76),Z5752,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3209,(R (R Z6651 u44 44) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z934,Z4400,Z7792,Z934⟩,⟨Z1759,(R (R Z5250 u79 79) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2514 113),(R Z6027 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,(R Z6832 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z7121 u44 44),(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4556,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R Z1946 u46 46),Z5510,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2778,Z6366,Z2778,Z2778⟩⟩,⟨⟨(R Z325 u8 8),(R Z3991 u8 8),(R Z7532 u44 44),(R Z325 u8 8)⟩,⟨Z1409,(R Z4799 u8 8),Z1409,Z1409⟩,⟨(R (R Z2159 u44 44) u46 46),Z5653,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z2998 u124 124),Z6552,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4246 u79 79),(R Z7714 u44 44),(R u76 Z601 76)⟩,⟨(R u29 Z1557 29),(R (R Z4878 u8 8) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),(R Z5823 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3299 120),Z6684,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u20 Z993 20),Z4433,(R Z7819 u44 44),(R u20 Z993 20)⟩,⟨Z1811,(R Z5272 u79 79),Z1811,Z1811⟩,⟨(R u113 Z2550 113),Z6072,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,(R Z6855 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z6882 u64 64),(R u65 Z20 65)⟩,⟨Z1065,Z4472,Z1065,Z1065⟩,⟨(R Z1843 u44 44),Z5419,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2604 113),Z6134,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z3774,(R Z7250 u44 44),Z180⟩,⟨Z1323,Z4620,Z1323,Z1323⟩,⟨Z1987,Z5549,Z1987,Z1987⟩,⟨(R u120 Z2869 120),Z6418,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4017 u8 8) u103 103),(R Z7581 u44 44),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),(R Z4821 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2209,Z5701,Z2209,Z2209⟩,⟨(R Z3048 u124 124),Z6592,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z4338 u103 103),Z7745,(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u80 Z1651 80),(R Z5216 u79 79),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5966,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3339,(R Z6747 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z6970 u64 64),(R u1 Z37 1)⟩,⟨Z1114,Z4512,Z1114,Z1114⟩,⟨Z1860,(R Z5446 u103 103),Z1860,Z1860⟩,⟨(R u49 Z2688 49),Z6198,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z3863,(R Z7346 u44 44),Z247⟩,⟨Z1356,Z4672,Z1356,Z1356⟩,⟨(R (R Z2056 u8 8) u56 56),Z5587,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u49 Z2907 49),Z6494,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4044 u8 8),(R Z7614 u44 44),(R u76 Z500 76)⟩,⟨(R u93 Z1493 93),(R (R Z4841 u8 8) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2238,(R Z5726 u103 103),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6620,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4373,Z7771,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,(R Z5236 u79 79),Z1734,Z1734⟩,⟨(R u49 Z2494 49),(R Z6004 u44 44),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3418,Z6807,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R Z7019 u44 44),(R u65 Z69 65)⟩,⟨(R u24 Z1155 24),Z4533,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1906 109),Z5476,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2763 120),(R Z6266 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z296,Z3886,Z7498,Z296⟩,⟨Z1388,(R (R Z4770 u8 8) u79 79),Z1388,Z1388⟩,⟨Z2107,Z5615,Z2107,Z2107⟩,⟨Z2978,(R Z6531 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z548 76),(R Z4210 u79 79),Z7699,(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4861 u8 8),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R Z5761 u103 103),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6658,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z979,Z4413,(R Z7799 u44 44),Z979⟩,⟨Z1763,(R Z5257 u79 79),Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6034,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R Z6838 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7144 u64 64),(R u65 Z116 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z4568,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z1956,Z5525,Z1956,Z1956⟩,⟨Z2787,Z6378,Z2787,Z2787⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z3996 u8 8),(R Z7539 u44 44),(R (R Z348 u79 79) u103 103)⟩,⟨Z1413,(R Z4803 u8 8),Z1413,Z1413⟩,⟨Z2171,Z5657,Z2171,Z2171⟩,⟨(R u60 Z3004 60),Z6560,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4251 u79 79),Z7718,(R u76 Z605 76)⟩,⟨(R u29 Z1567 29),(R Z4887 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2356 109),(R Z5837 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3310 120),Z6692,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u20 Z997 20),Z4444,(R Z7823 u44 44),(R u20 Z997 20)⟩,⟨Z1815,(R Z5279 u79 79),Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6082,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3555,Z6859,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,Z6909,(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4488,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5425,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6146,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3816,(R Z7271 u64 64),Z194⟩,⟨Z1330,(R Z4632 u103 103),Z1330,Z1330⟩,⟨Z1996,Z5554,Z1996,Z1996⟩,⟨(R u120 Z2877 120),(R Z6424 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4022 u8 8),Z7586,(R u65 Z440 65)⟩,⟨(R u29 Z1476 29),(R Z4827 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5710,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u60 Z3056 60),(R Z6600 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4349,(R Z7749 u44 44),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5222 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2472,Z5978,Z2472,Z2472⟩,⟨Z3353,Z6766,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R Z6985 u44 44),(R u1 Z41 1)⟩,⟨Z1140,Z4518,Z1140,Z1140⟩,⟨Z1864,Z5455,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z6208 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3874,Z7374,(R u14 Z265 14)⟩,⟨Z1360,Z4687,Z1360,Z1360⟩,⟨(R u120 Z2070 120),Z5596,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2927 113),Z6502,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,(R Z4196 u79 79),(R Z7622 u64 64),Z512⟩,⟨(R u93 Z1497 93),(R Z4847 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2269,Z5733,Z2269,Z2269⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6628 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z926,Z4378,(R Z7776 u44 44),Z926⟩,⟨Z1749,(R Z5240 u79 79),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6012,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3427,(R Z6811 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3704,(R Z7030 u64 64),Z88⟩,⟨Z1192,Z4546,Z1192,Z1192⟩,⟨Z1930,(R Z5482 u103 103),Z1930,Z1930⟩,⟨Z2770,Z6278,Z2770,Z2770⟩⟩,⟨⟨Z300,(R Z3942 u103 103),Z7514,Z300⟩,⟨Z1396,(R (R Z4774 u8 8) u79 79),Z1396,Z1396⟩,⟨(R u109 Z2121 109),Z5624,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z6538,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4220 u79 79),(R Z7705 u44 44),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z4868 u8 8) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),Z5781,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,Z6666,Z3259,Z3259⟩⟩,⟨⟨(R Z983 u84 84),Z4420,Z7806,(R Z983 u84 84)⟩,⟨Z1783,(R Z5261 u79 79),Z1783,Z1783⟩,⟨(R u49 Z2525 49),Z6050,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3500,Z6842,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z7154 u44 44),(R u65 Z126 65)⟩,⟨(R u29 Z1261 29),Z4587,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1967,Z5531,Z1967,Z1967⟩,⟨Z2807,Z6386,Z2807,Z2807⟩⟩,⟨⟨Z380,(R Z4001 u8 8),(R Z7549 u44 44),Z380⟩,⟨(R u20 Z1418 20),(R Z4807 u8 8),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2179,(R Z5664 u103 103),Z2179,Z2179⟩,⟨Z3011,(R Z6568 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4317,(R Z7726 u64 64),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1581 93),(R Z4893 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),Z5852,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R Z6708 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),Z4450,(R (R Z7831 u44 44) u64 64),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1821,(R (R Z5287 u79 79) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z6090,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3564,(R Z6864 u44 44),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z6950,(R u65 Z28 65)⟩,⟨Z1095,Z4493,Z1095,Z1095⟩,⟨Z1852,Z5433,Z1852,Z1852⟩,⟨Z2628,Z6156,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z207 1),Z3824,(R Z7275 u44 44),(R u1 Z207 1)⟩,⟨Z1342,Z4651,Z1342,Z1342⟩,⟨(R Z2003 u47 47),(R Z5564 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2887 120),Z6432,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4027 u8 8),(R Z7596 u64 64),(R u14 Z466 14)⟩,⟨(R u93 Z1485 93),(R Z4831 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2229,Z5716,Z2229,Z2229⟩,⟨(R (R u60 Z3074 60) u64 64),Z6606,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z830,Z4361,(R (R Z7753 u44 44) u64 64),Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5226 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,Z5990,Z2478,Z2478⟩,⟨Z3378,Z6793,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R Z6991 u64 64),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),(R Z4524 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,Z5459,Z1868,Z1868⟩,⟨Z2734,Z6216,Z2734,Z2734⟩⟩,⟨⟨Z277,Z3878,(R Z7380 u44 44),Z277⟩,⟨Z1370,Z4692,Z1370,Z1370⟩,⟨(R u120 Z2075 120),(R Z5600 u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2946,Z6510,Z2946,Z2946⟩⟩,⟨⟨Z530,(R Z4200 u79 79),Z7688,Z530⟩,⟨(R u29 Z1502 29),(R (R Z4851 u8 8) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u76 Z2275 76),Z5741,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3205,(R Z6636 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R Z930 u84 84),Z4388,(R (R Z7781 u44 44) u64 64),(R Z930 u84 84)⟩,⟨Z1753,(R Z5246 u79 79),Z1753,Z1753⟩,⟨(R u113 Z2510 113),Z6020,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R Z6817 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z7091,(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),Z4550,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1937,Z5489,Z1937,Z1937⟩,⟨(R u120 Z2774 120),Z6358,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z318,(R (R Z3983 u8 8) u79 79),Z7519,Z318⟩,⟨Z1404,(R (R Z4778 u8 8) u79 79),Z1404,Z1404⟩,⟨Z2145,Z5638,Z2145,Z2145⟩,⟨(R Z2994 u124 124),(R Z6544 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4231 u79 79),Z7710,(R u80 (R u76 Z597 76) 80)⟩,⟨Z1553,(R Z4874 u8 8),Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z5802,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3292 120),Z6676,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z988,Z4426,Z7815,Z988⟩,⟨Z1789,(R Z5267 u79 79),Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z6062,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,Z6848,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7169 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z4596,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z5535,Z1972,Z1972⟩,⟨(R u120 Z2818 120),(R Z6399 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z386,(R Z4006 u8 8),Z7554,Z386⟩,⟨(R u60 Z1426 60),(R Z4813 u8 8),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2183,Z5675,Z2183,Z2183⟩,⟨Z3038,(R Z6575 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4324,Z7733,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5208 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z5875,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,Z6721,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z1005 20),Z4463,(R Z7842 u64 64),(R u20 Z1005 20)⟩,⟨Z1828,(R Z5296 u79 79),Z1828,Z1828⟩,⟨(R u49 Z2579 49),Z6108,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z6869,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39337 ok39337)
