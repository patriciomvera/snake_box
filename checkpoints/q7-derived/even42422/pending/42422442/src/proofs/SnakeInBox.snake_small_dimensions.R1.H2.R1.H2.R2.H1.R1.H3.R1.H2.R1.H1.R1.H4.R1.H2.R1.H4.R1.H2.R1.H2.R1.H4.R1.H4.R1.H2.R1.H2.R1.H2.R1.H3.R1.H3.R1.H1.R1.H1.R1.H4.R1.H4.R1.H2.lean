import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s39496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153056760108089528) (lf 134152230699056) (lf 57349)) (node (lf 10330573028832560988180) (lf 1143997876692082712) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 7896071240443822080028) (lf 1564735) (lf 1564735)) (node (lf 15101272277) (lf 1130534360165761072) (lf 15101272277) (lf 15101272277))) (node (node (lf 13355901063) (lf 3277079) (lf 7969876235535350530084) (lf 13355901063)) (node (lf 1368103) (lf 864790088998453300) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 8265006135112823734324) (lf 15503777927) (lf 15503777927)) (node (lf 9445746397716005191888) (lf 8559919828922833928200) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11745239183) (lf 3539285) (lf 1153051259327840312) (lf 11745239183)) (node (lf 97318524510375) (lf 1144031964036055126) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436383245) (lf 16845471756) (lf 5436383245) (lf 5436383245)) (node (lf 9076870068535266164902) (lf 8560262102494514708488) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 107212047671312) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416606375) (lf 7084252369413516525592) (lf 12416606375) (lf 12416606375)) (node (lf 119311307530437) (lf 16845930564) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679219) (lf 135249863294996) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597573) (lf 9445881521099734106334) (lf 134153572876356) (lf 1597573)) (node (lf 972878684850667656) (lf 954852741669879836) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325151) (lf 7822203200455068467230) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 891820488761327684) (lf 1810635) (lf 1810635))) (node (node (lf 684626317392527492) (lf 3473695) (lf 7969876236634862157862) (lf 684626317392527492)) (node (lf 7046750217) (lf 1008913530995081268) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745221) (lf 7896161332227578953792) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876163) (lf 114358336749576) (lf 1876163) (lf 1876163))) (node (node (lf 26939175837705) (lf 3440993) (lf 1153040265150922822) (lf 26939175837705)) (node (lf 3288719377) (lf 5829873768000938803216) (lf 3288719377) (lf 3288719377)) (node (lf 14966907023) (lf 792718756098211854) (lf 14966907023) (lf 14966907023)) (node (lf 893035) (lf 127552744914956) (lf 893035) (lf 893035))) (node (node (lf 6641530511650192507012) (lf 810737552788455440) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 7379481339386699038744) (lf 4362543157) (lf 4362543157)) (node (lf 48934106587159) (lf 16846274670) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706483601589) (lf 114359276273686) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 134154915053656) (lf 4630618117)) (node (lf 990878240020267148) (lf 864780749256523806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 8265042151815214858270) (lf 581699) (lf 581699)) (node (lf 123160135106716) (lf 1130517868967493702) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 1946263563) (lf 3506491) (lf 8781478938181588418608) (lf 1946263563)) (node (lf 11745452171) (lf 963877535526600768) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 698134917183275016) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 7969741112153366380552) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 3211631) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 9371657637358869921808) (lf 16308936883) (lf 16308936883)) (node (lf 1843409) (lf 1130522263658627092) (lf 1843409) (lf 1843409)) (node (lf 1958063) (lf 1153040261258608652) (lf 1958063) (lf 1958063))) (node (node (lf 10256777031044749778950) (lf 1008885487810928656) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 516147) (lf 7822320290746845429784) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 792724804284579878) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023667) (lf 91270471270436) (lf 2023667) (lf 2023667)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 6494001601647080685604) (lf 2617319431)) (node (lf 1335331) (lf 810743593928343587) (lf 1335331) (lf 1335331)) (node (lf 954873085387358340) (lf 7896071250339426730030) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1826975) (lf 1130534362850115672) (lf 1826975) (lf 1826975))) (node (node (lf 17043571204103) (lf 3227975) (lf 8707908134668730171440) (lf 17043571204103)) (node (lf 846773498378748044) (lf 1144024267454660680) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8560226109437932765320) (lf 1130511267736879112) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 7969822176946659196936) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 7896071233846752313360) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1044920335768289302) (lf 16309215443) (lf 16309215443)) (node (lf 15906709681) (lf 8560027918612425900046) (lf 15906709681) (lf 15906709681))) (node (node (lf 14429708439) (lf 864780748853870616) (lf 14429708439) (lf 14429708439)) (node (lf 2056363) (lf 8264852999531353325596) (lf 2056363) (lf 2056363)) (node (lf 48933972287513) (lf 1130534359494672422) (lf 48933972287513) (lf 48933972287513)) (node (lf 16577798329) (lf 114360350015526) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 155655) (lf 2056427) (lf 108863999754296) (lf 155655)) (node (lf 119307280507029) (lf 878288799225069596) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 7896107269240841109532) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 140754334122032) (lf 14564368537) (lf 14564368537))) (node (node (lf 1140924421) (lf 3408153) (lf 8560181053094384680996) (lf 1140924421)) (node (lf 11745419399) (lf 900818886352986164) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 8265042163909842763828) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564909264) (lf 81372987424776) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 96217938911367) (lf 3178841) (lf 1153030369411907652) (lf 96217938911367)) (node (lf 96218744414351) (lf 1144037459110920259) (lf 96218744414351) (lf 96218744414351)) (node (lf 1495239061718728716) (lf 792718755963994124) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1908967) (lf 8781695088973470040072) (lf 1908967) (lf 1908967))) (node (node (lf 117108525670547) (lf 734170311808974864) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577405095) (lf 8264843990133075312664) (lf 16577405095) (lf 16577405095)) (node (lf 119311307415701) (lf 13959299099) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 6789149498030877360148) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597575) (lf 9408965512754617893054) (lf 118760544075846) (lf 1597575)) (node (lf 1286299) (lf 963856087936163868) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 7084360459103108497438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827019) (lf 972885282054144068) (lf 1827019) (lf 1827019))) (node (node (lf 900803498022609030) (lf 3309861) (lf 8560226090190170095654) (lf 900803498022609030)) (node (lf 3825508361) (lf 1144021519816441908) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852041) (lf 9371909865326282195008) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 135249057988616) (lf 1892515) (lf 1892515))) (node (node (lf 10035244958226898321416) (lf 3539297) (lf 9076770976141740277840) (lf 10035244958226898321416)) (node (lf 11879702673) (lf 7379400270195359711248) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074081079438) (lf 1044920335231418382) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1957999) (lf 7969732107153134878732) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 864770297789153296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 9371729699350954491928) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003799) (lf 2097179) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 135249997512726) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 130857453863016) (lf 10000343173)) (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 9371900839435329765406) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 1130531063107223622) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887580933094851559428) (lf 3408193) (lf 7969876242132420296752) (lf 9887580933094851559428)) (node (lf 15906250923) (lf 1144019869408149568) (lf 15906250923) (lf 15906250923)) (node (lf 119311039013061) (lf 1130485978969063432) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 6789194527430081380360) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638247921714299016) (lf 3342703) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 7822203192758487072784) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 1130537656821645332) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911023) (lf 107761669537806) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 1144003925214478352) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 7896161310237346398232) (lf 1548467) (lf 1548467)) (node (lf 9076770979996205891734) (lf 882796796832153638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4764852231) (lf 3326223) (lf 8560036937906308562980) (lf 4764852231)) (node (lf 417827) (lf 878307492130979886) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1130533264412213352) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 25840603750407) (lf 3457353) (lf 1153051258790969392) (lf 25840603750407)) (node (lf 1062952877562298508) (lf 963886874261880899) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1663051) (lf 1130522262853320712) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 7305793433487435923464) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 3391869) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 7896107262643771342864) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1130538756467507222) (lf 1744981) (lf 1744981)) (node (lf 17248886993) (lf 8560081961807954444302) (lf 17248886993) (lf 17248886993))) (node (node (lf 13745439023113) (lf 900809545872900120) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 7379481341585722294300) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210438467608) (lf 828759098861748272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985273) (lf 130853024677926) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 548875) (lf 25502253116) (lf 134152767569976) (lf 548875)) (node (lf 101715094446217) (lf 810733699330375708) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 8265096193911231774748) (lf 12953575599) (lf 12953575599)) (node (lf 14564270233) (lf 1130517868027969592) (lf 14564270233) (lf 14564270233))) (node (node (lf 4899151881) (lf 3391773) (lf 1153049058962374692) (lf 4899151881)) (node (lf 3825524773) (lf 954870335466537012) (lf 3825524773) (lf 3825524773)) (node (lf 57729796874311) (lf 9371900851529957670964) (lf 57729796874311) (lf 57729796874311)) (node (lf 942183) (lf 7674521149379438624776) (lf 942183) (lf 942183))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 8560262135479863541828) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 6420151563962208682000) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415695) (lf 936833944040112140) (lf 14027415695) (lf 14027415695)) (node (lf 15638241481) (lf 78074720927756) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525703317) (lf 702640711203520528) (lf 117108525703317) (lf 117108525703317)) (node (lf 16577257623) (lf 7084261376612771282968) (lf 16577257623) (lf 16577257623)) (node (lf 9003002018649834406084) (lf 14496784472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852679253) (lf 7969930269934786052116) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1335443) (lf 17249067233) (lf 17181491270) (lf 1335443)) (node (lf 1286173) (lf 1008913529384468508) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 9371756724247253647390) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2056403) (lf 1130533261996294212) (lf 2056403) (lf 2056403))) (node (node (lf 5033287691) (lf 3457327) (lf 1153040263003439142) (lf 5033287691)) (node (lf 7046897713) (lf 900827140743299136) (lf 7046897713) (lf 7046897713)) (node (lf 99135164195684672269221896) (lf 9371900862525073948744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605750792) (lf 3260771) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 9371648630159615164432) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 10403086356) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 7231916387398939181068) (lf 17114718443) (lf 17114718443))) (node (node (lf 17044108140551) (lf 954842291477176336) (lf 17044108140551) (lf 17044108140551)) (node (lf 1581241) (lf 7896017195049270280216) (lf 1581241) (lf 1581241)) (node (lf 103367511432038939215151126) (lf 1130494776941264932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162455) (lf 7674593214670058078230) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 130857722298476) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 963857187447791646) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5704851525) (lf 7084360467899201519662) (lf 5704851525) (lf 5704851525)) (node (lf 15101321431) (lf 972891879123910736) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3522881) (lf 7969885249331675054128) (lf 86321394720901)) (node (lf 11879620749) (lf 954873077803057219) (lf 11879620749) (lf 11879620749)) (node (lf 119310502109321) (lf 738675560167014408) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 7969786148149640167432) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3309941) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 7084360451406527102992) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 17248936169) (lf 129751902421006) (lf 17248936169) (lf 17248936169))) (node (node (lf 10268893319) (lf 702645109250031640) (lf 10268893319) (lf 10268893319)) (node (lf 1564851) (lf 9371909843336049639448) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 936839987327189019) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 129753378816036) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 1153012775078117412) (lf 9597689991)) (node (lf 1466531) (lf 954870335063883822) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 8265096203806836424750) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 193520556769360) (lf 1130538761970434152) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 9961448981879698046982) (lf 3244369) (lf 1153029269094957112) (lf 9961448981879698046982)) (node (lf 26941189349391) (lf 1008922871206674499) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663115) (lf 1130534357481406472) (lf 1663115) (lf 1663115)) (node (lf 15638257863) (lf 1153029265873731592) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 8265096187314162008080) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610181) (lf 11141341222) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153052362330144976) (lf 91269397528596) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 48929945346057) (lf 954846689523949592) (lf 48929945346057) (lf 48929945346057)) (node (lf 499765) (lf 9371729701549977747484) (lf 499765) (lf 499765)) (node (lf 14564384981) (lf 891809493645049904) (lf 14564384981) (lf 14564384981)) (node (lf 17248887001) (lf 101166881374256) (lf 17248887001) (lf 17248887001))))) (node (node (node (node (lf 1106053) (lf 1720444884563640382) (lf 114362363281476) (lf 1106053)) (node (lf 828746454143238280) (lf 878307490923020316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564831) (lf 9371954881531346681884) (lf 1564831) (lf 1564831)) (node (lf 680011) (lf 1130533261190987832) (lf 680011) (lf 680011))) (node (node (lf 110511187370119) (lf 3522845) (lf 8560081975002093977638) (lf 110511187370119)) (node (lf 3288653833) (lf 963877534721294388) (lf 3288653833) (lf 3288653833)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 942147) (lf 96766150443016) (lf 942147) (lf 942147))) (node (node (lf 44531361898509) (lf 3539291) (lf 7969930297422576746566) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 7822104113566684741648) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845521) (lf 140747891376140) (lf 16040845521) (lf 16040845521)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 878288798419763216) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675349635222) (lf 8264852997332330070040) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9003002017000365523092) (lf 16846225512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 90170020102166) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1409359877) (lf 17248821441) (lf 134154378182736) (lf 1409359877)) (node (lf 1279055281468424204) (lf 878297595452440606) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1153027620231119024) (lf 8265006123018195828766) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224371956932425629850) (lf 1130538759554515012) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476787339) (lf 3309875) (lf 7674674293757002055728) (lf 11476787339)) (node (lf 10920940896786848202788) (lf 954870336271843392) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 128106595147973) (lf 8265105231896812109908) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852597349) (lf 6494001586253917896712) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015049) (lf 3211625) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 7379409277394614468624) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 792718756500865044) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958119) (lf 1153029266142167052) (lf 1958119) (lf 1958119))) (node (node (lf 10256524826167014998022) (lf 963849490866135056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416622745) (lf 7822284261949826400280) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415303) (lf 891802896575283236) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684411689229664342) (lf 7674728322658879438870) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 13221798021) (lf 3358983) (lf 17181818990) (lf 13221798021)) (node (lf 999886538786652302) (lf 1008913529518686238) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377215173) (lf 8264952088618760306734) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827031) (lf 140751447654427) (lf 1827031) (lf 1827031))) (node (node (lf 702640716170477700) (lf 3260741) (lf 1153035865627951152) (lf 702640716170477700)) (node (lf 15906250893) (lf 1008916274136809507) (lf 15906250893) (lf 15906250893)) (node (lf 128107132035209) (lf 1130500272620437512) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 1153018270757289992) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (node (lf 64324987297813) (lf 8264952072126085890064) (lf 64324987297813) (lf 64324987297813)) (node (lf 102158438002440724053245970) (lf 1130500273559961622) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248936113) (lf 6493992582353198022670) (lf 17248936113) (lf 17248936113))) (node (node (lf 118208171532435) (lf 810737553325326360) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 7084261378811794538524) (lf 1466539) (lf 1466539)) (node (lf 53332287348761) (lf 1130522264866586662) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001705) (lf 17181212708) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10134610055) (lf 3293461) (lf 8560081973902582349860) (lf 10134610055)) (node (lf 12148056197) (lf 1008913530592428078) (lf 12148056197) (lf 12148056197)) (node (lf 13490512007) (lf 9371954891426951331886) (lf 13490512007) (lf 13490512007)) (node (lf 123709890961617) (lf 140754334679156) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 87420906365063) (lf 3342675) (lf 8560226100085774745656) (lf 87420906365063)) (node (lf 61026184060943) (lf 1144030866671910996) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315480645) (lf 140754333794312) (lf 7315480645) (lf 7315480645)) (node (lf 16040911015) (lf 1153030365385375752) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 9371954874934276915216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623812) (lf 12349300792) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153052362061512880) (lf 114359142055956) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 48932092846101) (lf 963853888912908312) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509721) (lf 1130522265537675312) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153056760913527000) (lf 118759067680816) (lf 1153056760913527000) (lf 1153056760913527000)))))) (node (node (node (node (node (lf 90117) (lf 1153055660596461752) (lf 135251742343216) (lf 90117)) (node (lf 10330573028832560988168) (lf 1144021517937393688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592303) (lf 8265006121918684200988) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493337) (lf 1130537658700693552) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 13356032135) (lf 3293463) (lf 8560172045895129923620) (lf 13356032135)) (node (lf 6912532487) (lf 878307492533633076) (lf 6912532487) (lf 6912532487)) (node (lf 8486466154191170060422) (lf 9371810779537410097204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714764496) (lf 78074452492296) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96217938911371) (lf 3359063) (lf 7674737355146901635140) (lf 96217938911371)) (node (lf 105015240155303) (lf 1144031961552699459) (lf 105015240155303) (lf 105015240155303)) (node (lf 7315529741) (lf 738675560435449868) (lf 7315529741) (lf 7315529741)) (node (lf 1908841) (lf 8707836055084459556872) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 98966985793588) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416606359) (lf 7379400274593406222360) (lf 12416606359) (lf 12416606359)) (node (lf 134704470319301) (lf 13288128539) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896979) (lf 17181081620) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1138823) (lf 9445881521099734106302) (lf 135253084520516) (lf 1138823)) (node (lf 972878684850651272) (lf 954848888547205148) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1581121) (lf 7895990176750040891422) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 1130512371275055172) (lf 2056413) (lf 2056413))) (node (node (lf 7379382255801213173892) (lf 3490079) (lf 8560172046994641551398) (lf 7379382255801213173892)) (node (lf 3825606693) (lf 1144013269854748707) (lf 3825606693) (lf 3825606693)) (node (lf 48933166948361) (lf 8265096213702441074752) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876131) (lf 118756383326216) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 3473761) (lf 1153049061244076102) (lf 44531361882121)) (node (lf 35737416622097) (lf 6420169578360718196752) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040648847) (lf 882790748645785614) (lf 16040648847) (lf 16040648847)) (node (lf 893029) (lf 129751768203276) (lf 893029) (lf 893029))) (node (node (lf 7822122132367603810436) (lf 878300893047848976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 7822203197156533583896) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 16846323828) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547861) (lf 118757322850326) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 135254426697816) (lf 2483200005)) (node (lf 990895282651873428) (lf 864777994370547742) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 614467) (lf 9371846796239801221150) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 972886381565771846) (lf 1826911) (lf 1826911))) (node (node (lf 1140957189) (lf 3522875) (lf 1153022671488221232) (lf 1140957189)) (node (lf 15772016811) (lf 1008911880586788928) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 1130480481410842632) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559497) (lf 3244399) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466515) (lf 6641611572038928285712) (lf 1466515) (lf 1466515)) (node (lf 15101206673) (lf 1044920335634071572) (lf 15101206673) (lf 15101206673)) (node (lf 17114718443) (lf 90169483231246) (lf 17114718443) (lf 17114718443))) (node (node (lf 10256777031044682629126) (lf 1008895936393117712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516123) (lf 7896107267041817853976) (lf 516123) (lf 516123)) (node (lf 9076798002144061571270) (lf 1130500274633703462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 96768029491236) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4764803079) (lf 3195149) (lf 6789149506826970382372) (lf 4764803079)) (node (lf 303139) (lf 878300895061114926) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 8265006131814288850990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587295) (lf 1130537661385048152) (lf 17114587295) (lf 17114587295))) (node (node (lf 25839664226311) (lf 3260743) (lf 8781695110963702595632) (lf 25839664226311)) (node (lf 1062952877965000868) (lf 1144024264971190339) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8560262138234951729288) (lf 1130512367248523272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8265006115321614434320) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130531059885998102) (lf 14430134419) (lf 14430134419)) (node (lf 17248919761) (lf 7674593210272011567118) (lf 17248919761) (lf 17248919761))) (node (node (lf 14429642887) (lf 864774695835664408) (lf 14429642887) (lf 14429642887)) (node (lf 2056347) (lf 9371657643955939688476) (lf 2056347) (lf 2056347)) (node (lf 53332287234073) (lf 1130537658029604902) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577667257) (lf 118758396592166) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 548871) (lf 7852630077) (lf 114361557975096) (lf 548871)) (node (lf 101715094462601) (lf 783715955829489692) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 8265042150715703230492) (lf 8523341871) (lf 8523341871)) (node (lf 15101272265) (lf 1130511270958104632) (lf 15101272265) (lf 15101272265))) (node (node (lf 1677860873) (lf 3424537) (lf 8560262117887677497380) (lf 1677860873)) (node (lf 15503581351) (lf 900827139937992756) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 9371846808334429126708) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214430691536) (lf 7674512142180183867400) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10671480967) (lf 3211609) (lf 7969930296323065118788) (lf 10671480967)) (node (lf 131403384971431) (lf 1144037463741677664) (lf 131403384971431) (lf 131403384971431)) (node (lf 1495254455284170764) (lf 1130500272888872972) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 15638257865) (lf 9003056017858387312648) (lf 15638257865) (lf 15638257865))) (node (node (lf 117110136283283) (lf 684626312694005776) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577405079) (lf 9371648634557661675544) (lf 16577405079) (lf 16577405079)) (node (lf 134705007206597) (lf 13959913552) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 9002758786880050085908) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1204363) (lf 2105599) (lf 127556637229126) (lf 1204363)) (node (lf 1302683) (lf 963877533110681628) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 7379508364282998194206) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056415) (lf 1130522266879852612) (lf 2056415) (lf 2056415))) (node (node (lf 900803498022609028) (lf 3227943) (lf 8707800042780114944038) (lf 900803498022609028)) (node (lf 7046897701) (lf 900825483422728227) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874249) (lf 9371954901322555981888) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 17180983304) (lf 1990891) (lf 1990891))) (node (node (lf 10035389073414974177288) (lf 3162467) (lf 1153040265822011472) (lf 10035389073414974177288)) (node (lf 1450159) (lf 7822122127965194256400) (lf 1450159) (lf 1450159)) (node (lf 1071978771065159822) (lf 1130531059349127182) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826438324271) (lf 8560027917512914272268) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957885309060) (lf 878307490117713936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 7084360455804573614104) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 2097307) (lf 65426780905495) (lf 65426780905495)) (node (lf 1103514964915290292) (lf 17181098006) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 134155988795496) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 954852741804097566) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1663171) (lf 8265105202209998159902) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 1130533262130511942) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720907) (lf 3440961) (lf 8560172052492199690288) (lf 86321394720907)) (node (lf 11476967565) (lf 1144019866924638272) (lf 11476967565) (lf 11476967565)) (node (lf 128107132035269) (lf 9127026696) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 7231916385199915925512) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248256140) (lf 3482023) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339638579221) (lf 7895990169053459496976) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 140754333892628) (lf 14027399313) (lf 14027399313)) (node (lf 17114718383) (lf 114358739402766) (lf 17114718383) (lf 17114718383))) (node (node (lf 87421443301511) (lf 1143993478645571600) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 8265096191712208519192) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061472918) (lf 1130511269750145062) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 114360215797796) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 8707610890496253411364) (lf 4764917767)) (node (lf 1351843) (lf 900815587817930787) (lf 1351843) (lf 1351843)) (node (lf 56630687883271) (lf 8265042160611307880494) (lf 56630687883271) (lf 56630687883271)) (node (lf 1585320401457315920) (lf 1130534363923857512) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9961376916589078724614) (lf 3375437) (lf 7674728341350577111096) (lf 9961376916589078724614)) (node (lf 1062952877964951692) (lf 963886881576763476) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 876619) (lf 1044920334828765192) (lf 876619) (lf 876619)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190509587) (lf 3416479) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 8265042144118633463824) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610195) (lf 11006148635) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248886961) (lf 82473304375316) (lf 17248886961) (lf 17248886961))) (node (node (lf 31337759301653) (lf 900803493190197272) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 7822203199355556839452) (lf 4362575901) (lf 4362575901)) (node (lf 12691792317210304249880) (lf 1130504673351368752) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443580633) (lf 134151559610406) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 286739) (lf 208914994790460) (lf 135252279214136) (lf 286739)) (node (lf 119307280490633) (lf 878300893853155356) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 9371900838335818137628) (lf 12953575583) (lf 12953575583)) (node (lf 8265118743802991411352) (lf 1130522266074546232) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 79791760533807327459983364) (lf 3440925) (lf 6789194543922755797030) (lf 79791760533807327459983364)) (node (lf 2617548809) (lf 963869282075574307) (lf 2617548809) (lf 2617548809)) (node (lf 44535120453641) (lf 8265105214304626065460) (lf 44535120453641) (lf 44535120453641)) (node (lf 843843) (lf 8559964864919107715080) (lf 843843) (lf 843843))) (node (node (lf 1187857) (lf 3391835) (lf 1153040265016705092) (lf 1187857)) (node (lf 7010555477762724118670) (lf 6641512492847125954576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 1044920335097200652) (lf 14966988999) (lf 14966988999)) (node (lf 1908937) (lf 81373255860236) (lf 1908937) (lf 1908937))) (node (node (lf 99516071190661) (lf 878287698908119056) (lf 99516071190661) (lf 99516071190661)) (node (lf 855785096216887446) (lf 7379409281792660979736) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8117540287063797563540) (lf 16846094424) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679221) (lf 1153035863748902932) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1597587) (lf 17249067201) (lf 118761215164496) (lf 1597587)) (node (lf 10478020865789331144716) (lf 1144003926019784732) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9445602264933595545776) (lf 7379562407478526738462) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1728667) (lf 1071964473856475204) (lf 1728667) (lf 1728667))) (node (node (lf 9597722763) (lf 3162419) (lf 8707908129171172032550) (lf 9597722763)) (node (lf 7046832137) (lf 954868679756480547) (lf 7046832137) (lf 7046832137)) (node (lf 99135754527527676485861384) (lf 8265105225299742343240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 8560027915313891016712) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605734408) (lf 3309923) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1581233) (lf 6420178585559972954128) (lf 1581233) (lf 1581233)) (node (lf 6510223433) (lf 738675560972320788) (lf 6510223433) (lf 6510223433)) (node (lf 1958123) (lf 7969786150348663422988) (lf 1958123) (lf 1958123))) (node (node (lf 47830836387863) (lf 954852740864573456) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515673) (lf 8264952076524132401176) (lf 1515673) (lf 1515673)) (node (lf 119311441748167) (lf 792723704772952100) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086116386390102) (lf 7305739397988488773654) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 135255768875116) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 963877533244899358) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 6778691653) (lf 7379508373079091216430) (lf 6778691653) (lf 6778691653)) (node (lf 1843423) (lf 1130522267685158992) (lf 1843423) (lf 1843423))) (node (node (lf 9731940485) (lf 3547567) (lf 8560181059691454447664) (lf 9731940485)) (node (lf 15906250917) (lf 954873085252239432) (lf 15906250917) (lf 15906250917)) (node (lf 128106595131529) (lf 747682759421771784) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3162487) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 7379508356586416799760) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933395) (lf 747682760361295894) (lf 5704933395) (lf 5704933395)) (node (lf 16040927441) (lf 135249460641806) (lf 16040927441) (lf 16040927441))) (node (node (lf 118207768879239) (lf 734173610880778264) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 9371954879332323426328) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 936839992360697894) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249001717) (lf 130852890460196) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 1351717) (lf 1008901980485435427) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371900848231422787630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 140754334580840) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 87420906365067) (lf 3195219) (lf 8560181064089500958776) (lf 87420906365067)) (node (lf 61026184060971) (lf 1008922877850550356) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436432453) (lf 1130537656016338952) (lf 5436432453) (lf 5436432453)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 9371900831738748370960) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 16845684774) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153052362330144944) (lf 101165002326036) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 48932092846103) (lf 954870333587488792) (lf 48932092846103) (lf 48932092846103)) (node (lf 499741) (lf 7084360458003596869660) (lf 499741) (lf 499741)) (node (lf 119311441764505) (lf 1130512369932877872) (lf 119311441764505) (lf 119311441764505)) (node (lf 17248886969) (lf 107763951239216) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1138821) (lf 1720444884563509310) (lf 118760409858116) (lf 1138821)) (node (lf 972861642219094152) (lf 900809546141335580) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2089151) (lf 6641611579735509680158) (lf 2089151) (lf 2089151)) (node (lf 1558297153620230170) (lf 1130537659237564472) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 84122371432581) (lf 3359007) (lf 8560118003799113007142) (lf 84122371432581)) (node (lf 7046832167) (lf 1008905279020367907) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852101) (lf 7896107289032050409536) (lf 48933703852101) (lf 48933703852101)) (node (lf 106994141370981130044981282) (lf 101164197019656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854089) (lf 3318163) (lf 8560226107782356140102) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 7895891089861657165840) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 1130485979371716622) (lf 16040730767) (lf 16040730767)) (node (lf 16040943787) (lf 107761535320076) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 783705503086960656) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974287171734) (lf 9371657641756916432920) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9003002018649834291348) (lf 15838961772) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 101165136543766) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483101701) (lf 17248821441) (lf 135253889826896) (lf 2483101701)) (node (lf 103914386137229) (lf 810737553727979550) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620096901296) (lf 9371810767442782191646) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101305045) (lf 140754334285892) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624270987) (lf 3424565) (lf 7969822198936891752496) (lf 13624270987)) (node (lf 1433771) (lf 963875879145439267) (lf 1433771) (lf 1433771)) (node (lf 110514274869385) (lf 9371909876321398472788) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059465) (lf 3228009) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920812058490978322) (lf 7822131135164449013776) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1513262256791027728) (lf 1130500273425743892) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16040911023) (lf 1153030365653811212) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 963859940119330832) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 7896071238244798824472) (lf 12953526425) (lf 12953526425)) (node (lf 119311441649815) (lf 972867689868099620) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684415537855905878) (lf 8560172038198548529174) (lf 1684415537855905878) (lf 1684415537855905878)))) (node (node (node (lf 1105927) (lf 3178761) (lf 135256305746036) (lf 1105927)) (node (lf 999903581552459926) (lf 1144003926154002462) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853765) (lf 9371756733043346669614) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587351) (lf 1044953871208480856) (lf 17114587351) (lf 17114587351))) (node (node (lf 1171471) (lf 3342661) (lf 8560262124484747264048) (lf 1171471)) (node (lf 12684927117) (lf 1008916274136809539) (lf 12684927117) (lf 12684927117)) (node (lf 128107668906121) (lf 828747552714588168) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3277175) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 9371756716550672252944) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1130504671606538262) (lf 14430150867) (lf 14430150867)) (node (lf 16040730801) (lf 6789140487533087719438) (lf 16040730801) (lf 16040730801))) (node (node (lf 14429642899) (lf 810731500307120152) (lf 14429642899) (lf 14429642899)) (node (lf 1466523) (lf 7379409283991684235292) (lf 1466523) (lf 1466523)) (node (lf 48934106505241) (lf 1044926383417786406) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249001689) (lf 96768163708966) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 11208351879) (lf 3162391) (lf 8560118002699601379364) (lf 11208351879)) (node (lf 15369412773) (lf 1144009971319988270) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497927) (lf 7379562419573154644020) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474265) (lf 76974940848136) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9731956871) (lf 3375445) (lf 1153035866164822072) (lf 9731956871)) (node (lf 61026049810447) (lf 1008923970718318627) (lf 61026049810447) (lf 61026049810447)) (node (lf 5033730061) (lf 1130481581190922252) (lf 5033730061) (lf 5033730061)) (node (lf 16577781959) (lf 7969930263337716285448) (lf 16577781959) (lf 16577781959))) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 5829873772398985314328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544182333624451366932) (lf 16845832248) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1153051262549885104) (lf 118757188632596) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 48932092846089) (lf 1008889885857701912) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548469) (lf 9371756723147742019612) (lf 1548469) (lf 1548469)) (node (lf 14564384969) (lf 1044931880975925296) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913526968) (lf 127555160834096) (lf 1153056760913526968) (lf 1153056760913526968)))))) (node (node (node (node (node (lf 286725) (lf 2089211) (lf 17181311024) (lf 286725)) (node (lf 10330573028832560971784) (lf 734173611149213724) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592287) (lf 9371810766343270563868) (lf 4362592287) (lf 4362592287)) (node (lf 14564368585) (lf 1130538758212337712) (lf 14564368585) (lf 14564368585))) (node (node (lf 1122313) (lf 3326231) (lf 8781532974780047196196) (lf 1122313)) (node (lf 56628003266567) (lf 900818886352863267) (lf 56628003266567) (lf 56628003266567)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 6493893499862860808200) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10671480971) (lf 3408215) (lf 7969885260326791331908) (lf 10671480971)) (node (lf 97318524477583) (lf 1144031966183538774) (lf 97318524477583) (lf 97318524477583)) (node (lf 7315431437) (lf 747682759690207244) (lf 7315431437) (lf 7315431437)) (node (lf 7047258185) (lf 1153040260990173192) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108257235091) (lf 109964249595939) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819308711) (lf 7822122132363240767512) (lf 12819308711) (lf 12819308711)) (node (lf 117112149942421) (lf 13288824902) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896947) (lf 6125057704176870785044) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1204359) (lf 9445881521099733975230) (lf 17181474884) (lf 1204359)) (node (lf 237595) (lf 954870333855924252) (lf 237595) (lf 237595)) (node (lf 11806208975238779568176) (lf 8264925058224903012382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810587) (lf 936856485035114564) (lf 1810587) (lf 1810587))) (node (node (lf 900799099506311300) (lf 3522847) (lf 1153029267886997542) (lf 900799099506311300)) (node (lf 3288637449) (lf 1144013272338382900) (lf 3288637449) (lf 3288637449)) (node (lf 57729259970569) (lf 9371900858127027437632) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 127552476479496) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398541) (lf 3490145) (lf 1153051260267364422) (lf 44533509398541)) (node (lf 4362477585) (lf 6641530507245635469328) (lf 4362477585) (lf 4362477585)) (node (lf 1071978771065159878) (lf 1130511268139532302) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941739) (lf 135249326424076) (lf 1941739) (lf 1941739))) (node (node (lf 7822230220957885309074) (lf 864770297587589136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 7895990173451506008088) (lf 3825639449) (lf 3825639449)) (node (lf 48934106488855) (lf 16510050422) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 127553416003606) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 17181638744) (lf 4630683653)) (node (lf 990895282651873420) (lf 878307491057238046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 680003) (lf 7896161313535881281566) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 1130522267014070342) (lf 6510338135) (lf 6510338135))) (node (node (lf 1946296333) (lf 3350935) (lf 7305793455477668479024) (lf 1946296333)) (node (lf 11879669925) (lf 1008911876090257472) (lf 11879669925) (lf 11879669925)) (node (lf 119310502125705) (lf 1130481580922486792) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549))) (node (node (lf 792713258540826760) (lf 3260783) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1990835) (lf 7084333429808762830864) (lf 1990835) (lf 1990835)) (node (lf 1712273) (lf 1130531059751780372) (lf 1712273) (lf 1712273)) (node (lf 16040943791) (lf 91268994875406) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 1008885487811190800) (lf 87421443301523) (lf 87421443301523)) (node (lf 11584834534455200006170) (lf 8265042148516679974936) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8191327264458147414166) (lf 828753601303609382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 101166076067876) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 7231871364596804927524) (lf 1543626759)) (node (lf 319523) (lf 864786790262095907) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9371810776238875213870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 1130538760896692312) (lf 1843297) (lf 1843297))) (node (node (lf 25840603766799) (lf 3293511) (lf 9003056039848619868208) (lf 25840603766799)) (node (lf 1062946280492531852) (lf 1144024269602144328) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8560262142083443769480) (lf 936833943771676680) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986864231) (lf 9002839845076273135624) (lf 7986864231) (lf 7986864231))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 9371810759746200797200) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 1130534358420930582) (lf 16309182611) (lf 16309182611)) (node (lf 17248919729) (lf 6789194530728616263694) (lf 17248919729) (lf 17248919729))) (node (node (lf 7895918115861830975622) (lf 878307490654584856) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 6641611578635998052380) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 12691792317210438565960) (lf 1130538757541249062) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17248985321) (lf 127554489745446) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 155659) (lf 25502318700) (lf 118759604551736) (lf 155659)) (node (lf 119307280507017) (lf 783712101566103580) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 9371846795140289593372) (lf 8523341855) (lf 8523341855)) (node (lf 123709622395033) (lf 1130512370469748792) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 40133852274697) (lf 3522841) (lf 8707908128071660404772) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 954862087988478004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 7896161325630509187124) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 82472499068936) (lf 942181) (lf 942181))) (node (node (lf 11745222791) (lf 3277145) (lf 8560226106682844512324) (lf 11745222791)) (node (lf 105015105872015) (lf 5756068777307456864272) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415751) (lf 1130504670935449612) (lf 14027415751) (lf 14027415751)) (node (lf 1908965) (lf 9076842994153359736840) (lf 1908965) (lf 1908965))) (node (node (lf 86321931657349) (lf 878285499884830736) (lf 86321931657349) (lf 86321931657349)) (node (lf 12013854871) (lf 6420178589958019465240) (lf 12013854871) (lf 12013854871)) (node (lf 121510330671253) (lf 16846028880) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 9002839851673342902292) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 17249067233) (lf 134153707094086) (lf 1335435)) (node (lf 1269907) (lf 1008895937198424092) (lf 1269907) (lf 1269907)) (node (lf 1441187619047669808) (lf 7822230222052832739358) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826971) (lf 1044942876092203076) (lf 1826971) (lf 1826971))) (node (node (lf 1138699) (lf 3326247) (lf 1153035864956862502) (lf 1138699)) (node (lf 7046733833) (lf 900825489529700416) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 7896161336625625464904) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 6125057697579801018376) (lf 1925283) (lf 1925283))) (node (node (lf 82209907429028706310520840) (lf 3195235) (lf 1153049061915164752) (lf 82209907429028706310520840)) (node (lf 12953460911) (lf 7895909104260166680592) (lf 12953460911) (lf 12953460911)) (node (lf 1071978771065127054) (lf 1130485979774369812) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826438291503) (lf 9076536751577721241612) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 900809545336029200) (lf 1237015) (lf 1237015)) (node (lf 1515701) (lf 7379508360984463310872) (lf 1515701) (lf 1515701)) (node (lf 103367511432038939215151174) (lf 2097403) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 7231862349700968775702) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 135255500439656) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 954849988058832926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1728707) (lf 9371909846634584522782) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 1130534361642156102) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731940491) (lf 3473729) (lf 1153029268558086192) (lf 9731940491)) (node (lf 15906201765) (lf 1144021520621748288) (lf 15906201765) (lf 15906201765)) (node (lf 114912455598217) (lf 10402988040) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 7305703361494888349704) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248256136) (lf 3178869) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864371) (lf 8264925050528321617936) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206673) (lf 10403102742) (lf 15101206673) (lf 15101206673)) (node (lf 16040960233) (lf 118756785979406) (lf 16040960233) (lf 16040960233))) (node (node (lf 10671562903) (lf 1144021517400522768) (lf 10671562903) (lf 10671562903)) (node (lf 1548443) (lf 9371900836136794882072) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 118758262374436) (lf 2023639) (lf 2023639)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 8781397866791225835556) (lf 4765048839)) (node (lf 1368227) (lf 900827139535339566) (lf 1368227) (lf 1368227)) (node (lf 12027736550504451858498) (lf 9371846805035894243374) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 193520556818520) (lf 1130537662458789992) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9961448974183116652550) (lf 3391821) (lf 7969876246530466807864) (lf 9961448974183116652550)) (node (lf 1433647) (lf 1008922871206674467) (lf 1433647) (lf 1433647)) (node (lf 614411) (lf 1130531058946473992) (lf 614411) (lf 614411)) (node (lf 16040927463) (lf 7969876220142187741192) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944596496389) (lf 3441021) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025301) (lf 9371846788543219826704) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 11007123492) (lf 48933972369429) (lf 48933972369429)) (node (lf 15638077617) (lf 7674521155976508391444) (lf 15638077617) (lf 15638077617))) (node (node (lf 48929945346069) (lf 900827138058944536) (lf 48929945346069) (lf 48929945346069)) (node (lf 532541) (lf 7895990175650529263644) (lf 532541) (lf 532541)) (node (lf 123709622509781) (lf 882802294390292528) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443580601) (lf 135251071254566) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 548883) (lf 2089087) (lf 17181376568) (lf 548883)) (node (lf 119309428007061) (lf 864780749122306076) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341567) (lf 8265105201110486532124) (lf 17114341567) (lf 17114341567)) (node (lf 778323) (lf 1044936279022436408) (lf 778323) (lf 778323))) (node (node (lf 84122371432583) (lf 3473693) (lf 7674638259462424887334) (lf 84122371432583)) (node (lf 7046750245) (lf 963869287243235380) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745223) (lf 9371909858729212428340) (lf 57730333745223) (lf 57730333745223)) (node (lf 942187) (lf 90169080578056) (lf 942187) (lf 942187))) (node (node (lf 9346855575561) (lf 3440987) (lf 1153049061109858372) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 7084234350616960499728) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1130531059214909452) (lf 16040730823) (lf 16040730823)) (node (lf 7449976939) (lf 6051207673089068548108) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 734173610343907344) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974287270054) (lf 7822131139562495524888) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9003002018649834406036) (lf 15570108443) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 9003056024455457079316) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7158066364012550996100) (lf 2105569) (lf 127557308317776) (lf 7158066364012550996100)) (node (lf 1279038238836817932) (lf 1144000075715338268) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231151800) (lf 7822284265248361283614) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2056395) (lf 1130534361507938372) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3195187) (lf 7231952435987167510576) (lf 11476770955)) (node (lf 7046897673) (lf 954868685058244672) (lf 7046897673) (lf 7046897673)) (node (lf 114912455614661) (lf 9371909869724328706120) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069))) (node (node (lf 79724190736521) (lf 3342691) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450129) (lf 6641539514444890226704) (lf 1450129) (lf 1450129)) (node (lf 5436416017) (lf 747682760227078164) (lf 5436416017) (lf 5436416017)) (node (lf 16040943791) (lf 7231952416195958210572) (lf 16040943791) (lf 16040943791))) (node (node (lf 47830836371475) (lf 954842291477438480) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 9371756720948718764056) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748119) (lf 828752501791981604) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684415537856004198) (lf 7674674279463350894614) (lf 1684415537856004198) (lf 1684415537856004198)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 17181802604) (lf 11074183301)) (node (lf 105014031999119) (lf 1008895937332641822) (lf 105014031999119) (lf 105014031999119)) (node (lf 5704818693) (lf 7822230230848925761582) (lf 5704818693) (lf 5704818693)) (node (lf 17114603743) (lf 1044949473161969744) (lf 17114603743) (lf 17114603743))) (node (node (lf 10537279629) (lf 3178821) (lf 7969930285327948841008) (lf 10537279629)) (node (lf 12685025421) (lf 963880277192015939) (lf 12685025421) (lf 12685025421)) (node (lf 128107668971721) (lf 1130494775062216712) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 8707655911099364409352) (lf 16443547813) (lf 16443547813))) (node (node (lf 5570207763) (lf 3211639) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 7822230214356251344912) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718232147) (lf 1130494776001740822) (lf 7718232147) (lf 7718232147)) (node (lf 16040927409) (lf 17181032462) (lf 16040927409) (lf 16040927409))) (node (node (lf 14429659287) (lf 711652308504789016) (lf 14429659287) (lf 14429659287)) (node (lf 1564827) (lf 6420178592157042720796) (lf 1564827) (lf 1564827)) (node (lf 48934106603545) (lf 1130517866820010022) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896681) (lf 134151425392676) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 7305703376888051138596) (lf 11208302727)) (node (lf 6778429477) (lf 1008901984982138926) (lf 6778429477) (lf 6778429477)) (node (lf 14430052551) (lf 8265105211006091182126) (lf 14430052551) (lf 14430052551)) (node (lf 141302345490649) (lf 1130537662727225452) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 96216999387275) (lf 3277139) (lf 1153030368606601272) (lf 96216999387275)) (node (lf 26941189316623) (lf 1144030864524427348) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315529803) (lf 1130538755527983112) (lf 7315529803) (lf 7315529803)) (node (lf 16577847527) (lf 7969885227341442498568) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (node (lf 6936804533563976614036) (lf 8265105194513416765456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 11812429872) (lf 64327403610133) (lf 64327403610133)) (node (lf 1071986469257216176) (lf 107762072190996) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 31337759285257) (lf 963853888912646168) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 7379508363183486566428) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509769) (lf 1130517867491098672) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248755897) (lf 108863462883376) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 1204357) (lf 1720444884026638398) (lf 127556503011396) (lf 1204357)) (node (lf 972878684850667668) (lf 900805692213452828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819226783) (lf 7084333437505344225310) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 1130538758749208632) (lf 1827037) (lf 1827037))) (node (node (lf 110511187370117) (lf 3408159) (lf 9002839861568947552294) (lf 110511187370117)) (node (lf 3825524745) (lf 1008905283517022260) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3375457) (lf 1153035867104346182) (lf 44531361898505)) (node (lf 1450033) (lf 8264825971336519286800) (lf 1450033) (lf 1450033)) (node (lf 16040681671) (lf 10403037198) (lf 16040681671) (lf 16040681671)) (node (lf 9224444023324234301610) (lf 114358605185036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136348821) (lf 783715955024183312) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989973884518550) (lf 6641611576436974796824) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1761367) (lf 16846258284) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 107762206408726) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 17181573200) (lf 4630585349)) (node (lf 121506572181645) (lf 810734798842003486) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 7822320294045380313118) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 936857579513495579) (lf 15101304989) (lf 15101304989))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 1400971) (lf 963875884313002048) (lf 1400971) (lf 1400971)) (node (lf 119311039013063) (lf 9371954912317672259668) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 7231871349203642138632) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559503) (lf 3309929) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482931) (lf 7895918111459421437968) (lf 1482931) (lf 1482931)) (node (lf 1712329) (lf 1130504671472320532) (lf 1712329) (lf 1712329)) (node (lf 2089199) (lf 1153035863212032012) (lf 2089199) (lf 2089199))) (node (node (lf 10256777031044749778962) (lf 963849490866397200) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 516157) (lf 8265006119719660945432) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 1044925283906158628) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783987) (lf 7969930271034297679894) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 17181868148) (lf 1006706695)) (node (lf 999903581552459918) (lf 1144001175226966046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907571875973) (lf 7379562416274619760686) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038111) (lf 1130531064315183192) (lf 14967038111) (lf 14967038111))) (node (node (lf 17043571204107) (lf 3162439) (lf 8707836077074692112432) (lf 17043571204107)) (node (lf 15906349221) (lf 1008916280780783688) (lf 15906349221) (lf 15906349221)) (node (lf 8560262142083443769540) (lf 1130504670667014152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 7305739390291907379208) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161191059) (lf 3309943) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7379562399781945344016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 1130511268676403222) (lf 16309199059) (lf 16309199059)) (node (lf 17248919785) (lf 7231862345302922264590) (lf 17248919785) (lf 17248919785))) (node (node (lf 10671546503) (lf 878300893584719896) (lf 10671546503) (lf 10671546503)) (node (lf 2056371) (lf 7822131141761518780444) (lf 2056371) (lf 2056371)) (node (lf 53332287332425) (lf 1130531060959739942) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001657) (lf 101166210285606) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13355835527) (lf 3211543) (lf 1153022670682914852) (lf 13355835527)) (node (lf 15369281669) (lf 1144021519413788718) (lf 15369281669) (lf 15369281669)) (node (lf 15503909063) (lf 7822284277342989189172) (lf 15503909063) (lf 15503909063)) (node (lf 141302345474257) (lf 7305541231908302716936) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 96217938927759) (lf 3391829) (lf 8560262128882793775160) (lf 96217938927759)) (node (lf 61026049777679) (lf 1008923970718318659) (lf 61026049777679) (lf 61026049777679)) (node (lf 7315480589) (lf 1130484879725854732) (lf 7315480589) (lf 7315480589)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 6420169582758764707864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623764) (lf 13153894427) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986913395) (lf 127553281785876) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330428896601853558792) (lf 1008913529116033048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 7379562406379015110684) (lf 12685058205) (lf 12685058205)) (node (lf 119311441666201) (lf 1130531061630828592) (lf 119311441666201) (lf 119311441666201)) (node (lf 1153056760913395896) (lf 129754184122416) (lf 1153056760913395896) (lf 1153056760913395896)))))) (node (node (node (node (node (lf 548869) (lf 2056435) (lf 107764488110136) (lf 548869)) (node (lf 84122774184073) (lf 711654507528044572) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 7822320292945868685340) (lf 8523358271) (lf 8523358271)) (node (lf 119311307448473) (lf 140749300785200) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1677795335) (lf 3375385) (lf 7969885242734605287460) (lf 1677795335)) (node (lf 10847144907794593103878) (lf 900818892459933748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 7896107282434980642868) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942032) (lf 8559928836122088685576) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745222795) (lf 3424599) (lf 8560181070686570725444) (lf 11745222795)) (node (lf 131403519221927) (lf 1144037461594194016) (lf 131403519221927) (lf 131403519221927)) (node (lf 1495254455284219972) (lf 1130494775330652172) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1621353597059760200) (lf 8707908112678497615880) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339626131) (lf 117660831105059) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416508055) (lf 7895909108658213191704) (lf 12416508055) (lf 12416508055)) (node (lf 134704738771141) (lf 16845946950) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 9002749779680795328532) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335431) (lf 9445881521099197104318) (lf 114362497499206) (lf 1335431)) (node (lf 253979) (lf 963859940924637212) (lf 253979) (lf 253979)) (node (lf 11806208975238779568176) (lf 9371729702649489375262) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827027) (lf 1130517868833275972) (lf 1827027) (lf 1827027))) (node (node (lf 900803497552822404) (lf 3195173) (lf 7969930279830390702118) (lf 900803497552822404)) (node (lf 7046832165) (lf 1144013269854871604) (lf 7046832165) (lf 7046832165)) (node (lf 57730333810761) (lf 8265105220901695832128) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 134149546344456) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398537) (lf 3514795) (lf 8560262142076933308496) (lf 44533509398537)) (node (lf 12953460911) (lf 7084252365015470014480) (lf 12953460911) (lf 12953460911)) (node (lf 999913480043151502) (lf 1130522263255973902) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941733) (lf 7231862344203410636812) (lf 1941733) (lf 1941733))) (node (node (lf 7822230218758660702340) (lf 864780748316999696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 8264925054926368129048) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254295) (lf 16846340214) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443416757) (lf 134150485868566) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 129757942218856) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 900806791725080606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 8265096195010743402526) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 1044943975603830854) (lf 8523620447) (lf 8523620447))) (node (node (lf 1946263557) (lf 3375425) (lf 7674728336952530599984) (lf 1946263557)) (node (lf 11879669901) (lf 1008913531800387648) (lf 11879669901) (lf 11879669901)) (node (lf 128106595147913) (lf 1130484879457419272) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733))) (node (node (lf 936828446616682632) (lf 3285391) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 7379481334988652527632) (lf 16308920467) (lf 16308920467)) (node (lf 15101206729) (lf 1130533258775068692) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 96766553096206) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 1008913528579162128) (lf 10268893331) (lf 10268893331)) (node (lf 1564861) (lf 9371846792941266337816) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571222) (lf 1130504672680280102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089207) (lf 107763145932836) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 7969741127546529169444) (lf 2617368583)) (node (lf 352291) (lf 864786796906020910) (lf 352291) (lf 352291)) (node (lf 1026937276495052932) (lf 7822320302841473335342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332690018385) (lf 140754334449752) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 25840603750411) (lf 3342663) (lf 9076843016143592292400) (lf 25840603750411)) (node (lf 1062952877965000844) (lf 963886879429279828) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8560262142083443753096) (lf 1130517864806744072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927751) (lf 1153022668803866632) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944596496403) (lf 3375485) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447589) (lf 7822320286348798918672) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 1130537656955863062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906513073) (lf 7674638246268285353998) (lf 15906513073) (lf 15906513073))) (node (node (lf 1253401) (lf 900803493189935128) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 7084333436405832597532) (lf 1548349) (lf 1548349)) (node (lf 12691760790363645214744) (lf 140754334040102) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248985305) (lf 129753513033766) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 286731) (lf 25502318652) (lf 127555697705016) (lf 286731)) (node (lf 119309428007063) (lf 810737553593761820) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581247) (lf 7896161312436369653788) (lf 1581247) (lf 1581247)) (node (lf 15101272217) (lf 936849887965347896) (lf 15101272217) (lf 15101272217))) (node (node (lf 4899086345) (lf 3375389) (lf 8781695104366632828964) (lf 4899086345)) (node (lf 3288653861) (lf 954862082686738484) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 8265096207105371308084) (lf 48933703852103) (lf 48933703852103)) (node (lf 827459) (lf 7231799291609604079624) (lf 827459) (lf 827459))) (node (node (lf 11745353871) (lf 3293529) (lf 1153035866970128452) (lf 11745353871)) (node (lf 131404458746023) (lf 5829855753602429288464) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040730827) (lf 882790748511567884) (lf 16040730827) (lf 16040730827)) (node (lf 15638241481) (lf 1153049057083326472) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339658901) (lf 734172510832263184) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819161239) (lf 6641539518842936737816) (lf 12819161239) (lf 12819161239)) (node (lf 134704470204565) (lf 14496235547) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1153029266679037972) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 17249067201) (lf 135253218738246) (lf 1597579)) (node (lf 1269899) (lf 1008892084880957468) (lf 1269899) (lf 1269899)) (node (lf 1441187618913452080) (lf 8264952079822667284510) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1728715) (lf 1130531062973005892) (lf 1728715) (lf 1728715))) (node (node (lf 1006739467) (lf 3457321) (lf 8560262118987189125158) (lf 1006739467)) (node (lf 3825606665) (lf 900825483422752832) (lf 3825606665) (lf 3825606665)) (node (lf 99135754527527676485877828) (lf 8265096218100487585864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 6493992579054663139336) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750796) (lf 3228003) (lf 8707908156658962727000) (lf 10035389090457605750796)) (node (lf 11879702673) (lf 8264843985735028801552) (lf 11879702673) (lf 11879702673)) (node (lf 1071978770662473870) (lf 9932333076) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1648378493627318318) (lf 6789194529629104635916) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 17044108140563) (lf 900827137522073616) (lf 17044108140563) (lf 17044108140563)) (node (lf 12953526425) (lf 7822230218754297856024) (lf 12953526425) (lf 12953526425)) (node (lf 103366625961301253300994070) (lf 747687708499165220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 8560027923010472411158) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 17181769832) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 954870333990141982) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 9371954882630858309662) (lf 1613893) (lf 1613893)) (node (lf 8523603999) (lf 140754334302278) (lf 8523603999) (lf 8523603999))) (node (node (lf 10537246859) (lf 3506497) (lf 7674737344151785357360) (lf 10537246859)) (node (lf 12685025445) (lf 954873083104755784) (lf 12685025445) (lf 12685025445)) (node (lf 128107668906181) (lf 16845438984) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 7674638242969750470664) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248239752) (lf 3195253) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412517) (lf 9371729694952907980816) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 17248936173) (lf 127552879132686) (lf 17248936173) (lf 17248936173))) (node (node (lf 118208171548823) (lf 734172511369134104) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 8265105198911463276568) (lf 2056381) (lf 2056381)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 127554355527716) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 79187223900077411688054791) (lf 3490065) (lf 9002758795676143108132) (lf 79187223900077411688054791)) (node (lf 1400995) (lf 954858784151683107) (lf 1400995) (lf 1400995)) (node (lf 12027664485213765386246) (lf 7896161322331974303790) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 193520556818512) (lf 1108013062084804712) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9961448981879765196806) (lf 3457357) (lf 8560172056890246201400) (lf 9961448981879765196806)) (node (lf 26941189349415) (lf 1008922875703066708) (lf 26941189349415) (lf 26941189349415)) (node (lf 1925323) (lf 1130533257969762312) (lf 1925323) (lf 1925323)) (node (lf 16577798375) (lf 8560172030501967134728) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004497941) (lf 3473789) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 7896161305839299887120) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158293) (lf 16845668388) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248690353) (lf 90169885884436) (lf 17248690353) (lf 17248690353))) (node (node (lf 31337759301641) (lf 954852741401444376) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 8264925057125391384604) (lf 4094074909) (lf 4094074909)) (node (lf 119311441764553) (lf 1130511270421233712) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443449529) (lf 17181229094) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1720444884563640414) (lf 108864805060676) (lf 77978150488493595035746308)) (node (lf 119309428007049) (lf 864776894858919964) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564847) (lf 9371909845535072895004) (lf 1564847) (lf 1564847)) (node (lf 778315) (lf 1130531062167699512) (lf 778315) (lf 778315))) (node (node (lf 110510650499207) (lf 3490077) (lf 7969786164642314584102) (lf 110510650499207)) (node (lf 3825606695) (lf 963869282075697204) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964745) (lf 9371954894725486215220) (lf 48933166964745) (lf 48933166964745)) (node (lf 876611) (lf 91268592222216) (lf 876611) (lf 876611))) (node (node (lf 26939175854093) (lf 3490139) (lf 1153055658179723332) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 7379382255796850196496) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027382927) (lf 1130533258238197772) (lf 14027382927) (lf 14027382927)) (node (lf 7449960523) (lf 90169349013516) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136316053) (lf 711647910458277904) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974287270038) (lf 7895918115857467949080) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9002984002601856041108) (lf 15570526312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852564533) (lf 1153055654958497812) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 872488965) (lf 2105537) (lf 129756331606096) (lf 872488965)) (node (lf 1279055281468424212) (lf 1144021518205829148) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1153027620231151792) (lf 7896071241543333707806) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1663131) (lf 1130537660042870852) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3277107) (lf 7305739412282139934768) (lf 13624254603)) (node (lf 10920724719606016802824) (lf 954868679756505152) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 119310502125765) (lf 9371954905720602493000) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315726437) (lf 1153011673687425032) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059469) (lf 3178857) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460881) (lf 7084261372214724771856) (lf 12953460881) (lf 12953460881)) (node (lf 6510223377) (lf 1130494775867523092) (lf 6510223377) (lf 6510223377)) (node (lf 17114718439) (lf 1153022669072302092) (lf 17114718439) (lf 17114718439))) (node (node (lf 47830836371463) (lf 954870333050617872) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953526453) (lf 7379562404179991855128) (lf 12953526453) (lf 12953526453)) (node (lf 122610110881991) (lf 882795697320525860) (lf 122610110881991) (lf 122610110881991)) (node (lf 1684415537856004182) (lf 8560117995003019984918) (lf 1684415537856004182) (lf 1684415537856004182)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 135255903092846) (lf 13221666949)) (node (lf 855771350710796430) (lf 1008893184392585246) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 7896017207143898185774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321375) (lf 1130531063778312272) (lf 15101321375) (lf 15101321375))) (node (node (lf 10537246853) (lf 3195205) (lf 8560226095687728234544) (lf 10537246853)) (node (lf 15906349233) (lf 963880284506996808) (lf 15906349233) (lf 15906349233)) (node (lf 119311039013001) (lf 792718755695558664) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 8781442887394336833544) (lf 15369543845) (lf 15369543845))) (node (node (lf 3422740499) (lf 3228023) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 7896017190651223769104) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151123) (lf 792718756635082774) (lf 5839151123) (lf 5839151123)) (node (lf 17248936145) (lf 6125057700878335901710) (lf 17248936145) (lf 17248936145))) (node (node (lf 10671546515) (lf 783709901133471768) (lf 10671546515) (lf 10671546515)) (node (lf 2056383) (lf 6641539521041959993372) (lf 2056383) (lf 2056383)) (node (lf 53332287348809) (lf 972868789379727398) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896665) (lf 135250937036836) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 7969786163542802956324) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 1008901980485607470) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 9371909855430677545006) (lf 15503794375) (lf 15503794375)) (node (lf 141302345490641) (lf 1130537662861443182) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9731956875) (lf 3293523) (lf 7969930289725995352120) (lf 9731956875)) (node (lf 61026184060967) (lf 1144030862041055299) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436432397) (lf 140747891343368) (lf 5436432397) (lf 5436432397)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 9371909838938003128336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 16845766704) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153052362329948336) (lf 108861583835156) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 48929945329673) (lf 963859940656201752) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581245) (lf 7896017197248293535772) (lf 1581245) (lf 1581245)) (node (lf 15101272279) (lf 972874286937866288) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 114361021104176) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 1335429) (lf 14093884494345342271550) (lf 129755526299716) (lf 1335429)) (node (lf 7969822186296669536392) (lf 900827138327379996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325167) (lf 7379481342685233922078) (lf 17114325167) (lf 17114325167)) (node (lf 1810643) (lf 140754334187576) (lf 1810643) (lf 1810643))) (node (node (lf 110511187435657) (lf 3440927) (lf 1153022670817132582) (lf 110511187435657)) (node (lf 7046897703) (lf 1008905279020490804) (lf 7046897703) (lf 7046897703)) (node (lf 44535120437257) (lf 9371846814931498893376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990885) (lf 108860778528776) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398543) (lf 3408225) (lf 8560262136579375169606) (lf 44533509398543)) (node (lf 4362477615) (lf 9371630615761105649680) (lf 4362477615) (lf 4362477615)) (node (lf 13624729743) (lf 738675560569667598) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 118756651761676) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283269) (lf 878297594512916496) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 7084333434206809341976) (lf 1515577) (lf 1515577)) (node (lf 65426915254355) (lf 15973179502) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443662517) (lf 108861718052886) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 127557845188696) (lf 1409392645)) (node (lf 846763051944411276) (lf 878300893987373086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 7896107270340352737310) (lf 565315) (lf 565315)) (node (lf 14832803997) (lf 936857584546742342) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3391803) (lf 8707691961886615994416) (lf 1155085)) (node (lf 1925291) (lf 963875879145463872) (lf 1925291) (lf 1925291)) (node (lf 128107132035271) (lf 9371954913417183887446) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 7674593206973476683784) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316510998665) (lf 3162479) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170899) (lf 8264852992934283558928) (lf 12148170899) (lf 12148170899)) (node (lf 14027399313) (lf 1130511268542185492) (lf 14027399313) (lf 14027399313)) (node (lf 17114718383) (lf 8560262104693537964044) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777027746147745798) (lf 963877532305375248) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499739) (lf 9371810764144247308312) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 140748495478820) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 8560226081394077073430) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 17181884534) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 1144021518340046878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404162) (lf 7822284274044454305838) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2089183) (lf 1130533263338471512) (lf 2089183) (lf 2089183))) (node (node (lf 25839664226315) (lf 3211591) (lf 1153040263674527792) (lf 25839664226315)) (node (lf 15906152589) (lf 1144024264971190307) (lf 15906152589) (lf 15906152589)) (node (lf 7969930299079227113608) (lf 882790748243132424) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986815079) (lf 7674674271766769500168) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 3342711) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 7822284257551779889168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (node (lf 15906709713) (lf 7305649321597894688782) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171532423) (lf 864774695634100248) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 7895918118056491204636) (lf 1400987) (lf 1400987)) (node (lf 53332287332377) (lf 1130533259983028262) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577798361) (lf 107763280150566) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 11208417415) (lf 3227927) (lf 7305793448880598712356) (lf 11208417415)) (node (lf 1026919682161262724) (lf 864790095440904244) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036103) (lf 7896071253637961613364) (lf 14430036103) (lf 14430036103)) (node (lf 141302345441489) (lf 7969624018563054534664) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10671497359) (lf 3424597) (lf 1153049060304551992) (lf 10671497359)) (node (lf 91277957943850287122137102) (lf 1008923977362178134) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7315529797) (lf 10403020812) (lf 7315529797) (lf 7315529797)) (node (lf 15503777959) (lf 1153035862943596552) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 6641530511643681980440) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308434414017740820) (lf 13154607172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852679251) (lf 134150351650836) (lf 7852679251) (lf 7852679251))) (node (node (lf 10330573011789929414664) (lf 1144003925751349272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548445) (lf 7822284264148849655836) (lf 1548445) (lf 1548445)) (node (lf 14564384921) (lf 1130533260654116912) (lf 14564384921) (lf 14564384921)) (node (lf 1108019664322756792) (lf 130853695766576) (lf 1108019664322756792) (lf 1108019664322756792)))))))
set_option maxRecDepth 524288 in
private def p39496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a662ff821ca52f1f341cc459b840e029a2cbc5970c3e166a94ac7c10d654a4e02480a6a5231f342e44465888e1192947c471251b03b443388e0a51718fc12052718c5e18a42e148d791ae25940369270a51301142b9815308ae06fc46a887b92c621ea943c62f0b854a16223805308c5494e176872e89871bc422484c324a54a0e18291c0a5031b9c397527f8dce11c293ec7bd0d6549ee0319268a4f323144af527792ca24b434d52758f7249ce4a6895392c6254a938c8df242549be21f803d08ad49ae223926a8f77224444e47b7847606a2348c7bb0d221eda936c03d23f549ae02b84cf08c949a622086e90b4611ca933c3072381499610b80a885ab1df43dc42c785aa0b1c1f2526391ca498c383483f907e2352931c91b127949868f98936a3f710fc361857108ad172e22484bb23f517262e486270b95497e2f9925d8ab6171a8fec57308ad161e369858723f9454e2239152a4b71ba42d5847290bf246c42f5259841a495e03980a687371bec03b848287330e641e8839a90cf256443352558d5e1a94929c5bb0905494600c81e49103251c440437f8a8647aa1bdc37f07920dea927c2270c8e103440d9143049d493632c84750b85492e0e7865d0b8d49260c8863f0b29491e2a092458ca61a1a921c65f0e7a20828ccc41f233121363e3884ca48349049218fcf0552403a921c2ad056a3f12920cea51d360aac74a523f8dbe1ae43be8707126e258c4a987b4a47b41747ec83591f0548ee7448ea706b23a5291cc4050c9247627d1d2391ef640340f58fa2a47348e47b981f31ed548e60fc81ed1f3548de0ad81a0a46b151c3059233906a1a22918c52d0a4a02ec08845858b0a18e2917c105006948b620b8392a457056c0f252298c56149a12dc22b23c6096a913c83f126d48960ad81a6a44702cc08852218cb218e221dc41108751a2e30e86210a49096e330825a8d131a2c30e868891870f1446988c288cf111c36984670c7e163c217521f8c7e10ba90ec2e305d60af406c425d883a0972122c2290489486e32b8682a43302cc06c455d8aba1e324a7c8df12ca253a90bc26f057a00d246ec0fb029920fe41f88dd08e1485601386b2a4271bac238c44108e14846220806d08e5483e10691d2a41b015c0d1520b84da1be4359520982c216d42b352078df201d4146520591ba258c42d520385760c4a900c57923ff25b447fc96111fd47f622384d123f7013423251f98d66201c3c5863892d3100c213485192d221448fbc91f0cd947d61f5842888db110423651f392c623728f8d1f123e63f941478fcea3e70a9c14d8fc0a3e33f0c7fd82951fb547be03880770a4d47b604185268f13201c3c451eb8ca61a0a3c4c7890c7147a615d91e7817204428f2d1e5024a045c7a551e59e22047c78e51e382b6068a8f0c6630842209a8aac41922a947668ec866ca3bf201432d87d110492436201890ca3bb0fb432291db8cde476621591d7924a249c46751d58456096a21dc2bb064e0c6211bc5dd0cd106ae112866d0aea08da0d2c1a5003a06aa21cc26b00961b541b5827e815710ec1e38438815302ac00c80a8a3a701cc054484380ae1182420c017108621028e8c8050f7a2094313878ca39f19bc8e6c81d239725d448e5179864e45e2445c9611115461e0058001230d472620f8828a38f1b2422f51c584da0a328e1c26d0dfe0a3243cc3b31001213620d88228b17213443c45838b06162c31c51c184da1bcc14651bf81720c2408851bd868a0f928ddc7a70ffd46e619e8394a36f015c0d3490d87da10aa424c849121a179a414c805105146d62238466a367111c1358059006946c6367845e927f1b3c233487592ca21d22dfc963127d144e28685130b7e18e28d7c6d700b2118a453c965114d46b62b98bc0817b08bc05e430186060c041f251878bce461c22b4907928e243244dc907113546ae28b85150631215e452866f10ae24a28d0d1a1113546a63948318a34f091c31183e4a27318f489c51a5821e0c628d1c3ff048546864bb891ca33f066c0c48034a33b06140ca8034a3370aec18c42438c7e090a12ec6610456043c12e5199900a197c3a58826a32f0fe421b518b8452462a8cac17f11b221de4a38876a327259446b5191923a240e4bb8902a31f224448f518da292247a483c97712cd214e4298906a3170fe412251898bce461e46b89651215208e4028822a30b235c4b28938a307101c2058c5ca30322ec4b0896ca2ff0aec18a517d912e25c28bdc0bf0e3e45ca8bcc3f7086145de1da913ea2eb09bc13883e4a2e70aec1735171852a3f5a8b7d15d085145b6464889192d62242437d15d084d215642a886ea2d70fec1705169821209728b3c44b089a18e22d8c5510b6145960b2878f0b29458e19e916185760fec1f2515f844a08da8aed1491191456e1fe9159831e10ba8abc24504820ff40d351558456073412d51538da61192468c85711a124ae41f892b0d3545460e882209163252c458514f82b600d28a6c22b04b9452e2ad8594a29325ac4b45147918e45164bb889aa28725f4451c927114525d64bb8974a28302fc173513f87ea10c289ec3fb05c544ee4ba8977118d44e61ff8244912f215444b5137825e44d6448896b10d5090e1148191048510be1148242885b10bc1de842ca26708941f58236a263089c3248405049d) (ReplayFast.packedGroup 6 0x4c4410982170b0e3f2c97e85290eaa052c7945311a60e455c7e592fd25e63d7c294875502964c3a983d157260e4c4410982170b0e14a47e592fd1e5202540a591eb26153ca61bd8b531f8a3dbc1ab8fd49e2b3c542d28f28a6234c1c98882111f964bf48ab8f5f261e02540a58529262e47ac7e053179f92110490988df262b019c1328f6f1e2e3e640a9803f015e2102988cfcb25fa4c1c8ab930b00ea4c44989d1fd02954c467af930f96d24c367e48fcd0b4a3e62985cfc126133f1414f8fcea2a7163c8a9530780ee120c34e804d08c54c163f48fd8a5e701dc4a35157809a0e6c36484650c12455c03b92ab1f95455e8ab804d02960292970c66304bd455e1cd894720ff1d54294439b9f960e6c03b92c487373f2c962804d1ebe3f2c241839b0d3a119483f8217260141fe304821d0b1e1ffa7afd3051ebe01cc83f894725c20124023804d25e63f2a7afc07320fe251c9708049009a00747e59157041a079420c914d0c4e187432b86130fd616627aecf5f090e3d72982c07325c200744b152f3841a026c97992fd9e86046478b52f396d24b4c97389350b262dac5b385d11f9941fe970801d00e6258c039820b25e63f12455c8ab050d3cae97e9089093a41fa793cf2b093a3c9a981c6f709053d867b084911ebd4bd67b0849d1eb94196834849d20c94b8697a807325c23f12980cfcf094e3f3297fc8030f0e200297ec491090e420a97ac07325e6251c29487511fb14bce7e792f50a524bcc8f592fb85623f0a1b8c3710b214be63678462a5ef00fc42052f592963f3c979c29f1f814bc60ad8962a5cf189c3178526a5b3105c1ca52d189e200d2962cfcf09223f22955cfcd091e3f22944c0cb0069421e32b914c92b3256484384912115496e92d9079052e41a292dc29f056241828fec52923d70c1c8b4c6f92389455e8ab9087090e42028abc49b091e41fa4bbc837015525ae33084212299259643b801692c707944b0c41912b719848a64959894e123c844494b8dfe120a4a3c6f1090524d68f5865325a124ce0f692889263111c955492f8452455a493c22b2589249602392e6923701c496c49198882496a125c22704950946113825084ef098c13b4239844a08e2119c225046508d6112823484a7089c129424f844e093a126c22704990a1e132828688e711042394917883a45a2469c4a123f9229646988a49133234c44c488d91a62232438c8d310e123ce49388f2918b249c492484f918a213a434c8c510d1218646288609173246c45c484b9236212a487c91b121d239648d88e49107246c44148ef929623ba474c94b11d122be4a588ae90db252c43648bb92c222ea460c96b118122d64b588b491db25ac47648f592ee23d2037c97700dd22de4a388b6908f251c4234915928e256a478c95911e122fe4b288be91672594459486392ca218a42cc96310b120f64b1883c8d3724d434d491392661a6a488c9310d3523e6497869a8c37246430d48f7922a186a47ac9110c3523ce48b861a9183244c30d455991f2156245fc8f30ab122e647b8558916f23d42ac43c591820f1245ac8bf07890cee45c833a916722d419d485991660cea423c8b7067501be42c806e802f211c00b4845908a005a41ec83d002d212e4258016909f213c00b528b84524a2a93fc06924fd49560409254873711241cd527b892e49ea903c26d240d1576403855ca41311349045243900a490a909c06d2425210e2238842a2f310448bc51b1888e46c249fc447127d471e22391c6a37f01ec8df5139845244e20b1c22d02c51e36403878c904320144104825900a2092413c805104d08fe114823e848308a412042478452091a13fc26b04fd118622384608e3b202438e44838892120a2b3c44d0acd0966115825884bf08ac12f42578456095a977c3f3101d118e223846288bf111c22f51c98cbe4722957c6fb255d4a0e03d9282a5db106c8ef51e1900a47828d7c447235d4bae1ec83d307290a3601a86a705194ba60e28034a5cf04fc05052e581e600d2971c07325c3082c05351d38416474a175c07504da0c1414642e585ca0f2c17552df8c4214aa96ec7410ee94b6e2e7816504394b6609c80a0a5af1f342e351fd808a47f296ac04d09b94b4e30e92d18c42149a942c6cf2509458e20b9162a59f0134053430f84da481c185830f070122b646288aca59b084c02492c887030e041f252cb8222488c05c876505d149e602684d124b1489e3709226910b49e444252c980ea029a963c93d0e0d4b1620c8256a587210446f52c18c5e1732180c26d051a0e0418052bf8af24af648f88fd92d623f28fec43f0d7647f295bd16d0849163622092b68b0b16342c24457887e115a95dc6e108e14ae60838034a56f169423952b5816e18e28e4c74b23914ace0a981ed037d4a4e10892928987020426152b18a4218e2957c44901021704241492d8e2a1cbc34d894112ca24b2956c00d01d94aae02b8462928b256c4a38944a4cf101c8e7c647239d004e37287150f7225544af8965118a24b4442869b002606fa296d2670a5314a4314852c90cb258c432494392b2250a954c213252549ae364926aa54f0404054526b8b1249aa45ec977117a0f12952c15303da4a8e2b9804502fd4a861fd837ca53b4a74049529f918a221294ec861118a239c237c44108dd4a6e10980490145)) (q (ReplayFast.packedGroup 6 0x241c2f285711e590b56001846901d63f2c03a91fd2109070e00680eb000611a47e580750b9e14ec22784dd0de64714034826d090a3f1434a81c31fae0e444788f99013e07cc3a241c39f8a173c16a81e703e6070c9788f988d2b35ac03a86f3238a0bb42428fd901de1f647eb40ef8cce01a437492690b46238447188671286245407780ed0f721a4405886950f0610344608979250220723a2c529126a1d144fe88aa91e314a449a8745138e22ae38892948a7714ec0068fc709a63f3a29dc00300d2003424286e108e247cc49b853b001a121437087070d724c147ea46df88d214a229dc53b05623f1229dc6e100d211c48f989370a5a3f447e187651fb1000e0018f5d1f91000e0018f571f91000e7e48fcb1e2e047c075800d090a12ec7af80030a7623c449d82b11f8e1aec38386df1f8a0e247eb400389761bfc03a91c5082e112408f831d04da3f1c3a086bb05da12144558fd30632011c36e82c10e0e00d449c893702a2464c432887b11a63dbc9788f9900ca03b400184570bbe3d6a7afcf1705620ecc7e24f179e2e03ac03a8f5d23fa41d27aec00d098a3f3278bc0eb00ea00342428fcb1e2e421497e8fc923d6131c25d86ff1fa63f3c7e391c50dba1aec1768707126e16fc397871505b23f427adc5d1037d3c5e7e18f1701d601d44928fcb001a22ae7e484bb11553c5e075807523d63c5c2948f579eae00327acc4f311e93d5e2638fce9e2f0034075807523d63c5c03284851f9212ec7e98fc71f321b7435d82071ede234c795d1850e0d3c5e7e5800d01d601d48f5809d013e01d413684851f92112425d86ff1fa63f1c8e286dd0d760bb43838939126e464c432850111a603b478b8f6f015a00d40c080d88bd7104c21b40eb9e863f047e580eb210a17ac00684851e56136c2698fc31f8e3f34034921305ea238443380ed0006237c8c991fb052e3f14796c7ed1fa93cae795829b1f9d3cae0758fc28bd700342f580eb23e13c9e14d908a81d703ac3b58fd88bd7131c7e4439b88360f92075c0eb073600342f58fc11f923f3c7938485242647cc49b8fc70d761c1a2f5c4d11f9903ae0758f4285ab49a42d1932481d73f041cd8f2726123f2c00684850bd603ac2e7800d090a3f2498692131fb2238c48a82d49e53224489942d58fba1fa47eb82d51fa903ae039892525fa3f24220921311be2384433806704ca3c5c05780eb04920794915815125ee3dba456c3cb048917ae006820b042217aa440c6b90e0d17ae03385cf090a3f247b7930d1f32484c4718881256514b635b870687373f047a1800d098a4c247e680771f9614b41cd89250bd50db61b685908737003410582111f9e019c13281e7087e12147e588ad017e3e646b58f6f008a234c2b9815311aa236441e8877120e02c41cd48ad9f9617ae2808f168a5b003425d8fc687374a940be85eb0bce0fbc11c86670b4223d44474287a3e6484a0e1cf6f1f8a07e47e6400d801a01d41cd80a9014e011c4a59312801b3d0c7e0800d0a5a070c90988e7115a1bac03482869e2b1b0c22b4287850e0bd47e1400d801a4bcc7e441c3801a4bcc83f400d9e8647c47e08f5f073614b479480a902263cac09f8fc91eae019490988e111c6219c440930b1eb203ac00680af03863c542d587e31e593d662968fcb2426238c48a88df1e4e11047af81b31e2e4c5428080491f8e454c7ea8fd90fba0b547eb4f57978616ac2d2930b1fae1f8c7e64f2b9ebe3e62794c39b1f9601dc053804d008e22ae9888f168a5b0e6c7e5852d11563d5c03a894b259e3d72455c52d1e520e6c7e588ab0fee14b47e5839b11564bcc7ad829720fe3d62455cf6125564bd2296c39b115601d44a58f2b00ea029c02380a90a5a052a795c8ab00ea252c1cd8fcb259e3caa832c3c707393ebe7d780ec9157419479487f711554226026931a91573f1483288ab1f8241fc9935085823e3f0a832c8ab25893eb631486869e4f1b8c375908891570e6c7af8fcb00ee251c98184830db63eb403280a701520134023811320ca3c9c057908505fa03b443388aaa10b423c24e90849f5b4b3c7d652ab809a01dc0534f299f964aac03b894726010e6e987821704264c5c1cd8f291ebe4bec7e487eb06f63e647b78fd526420d5c7e25321990e16ac3ef8fd6a5f7085c023932112b204fc97d531987f210ba987cf4326464c5c1cd8f5f261e025498c86f3238a1d0429453199e523d7c1cd9317261e04fc991932904223f247cc8fcd0b4a4b4c98c8cad0fda3dbc2ba8fd4a6533f047e29327852e3f0a991d323262e14a43a09206a5f73f1497d8fcea6474c8c7a1532591c6241c2f45323a62e0e6c7948f5f261e04fc8f8530f8a52249c987932301ca4c343a08c68a6474c3461f5321842e4c2a98fc0b701b14c7619f8162a62f01dc4a589471e524c5c09f8fcf1f820a6c7e1531780ee4c1e02380a487373f2c1cd930692b301d4052439b8736256479480470d92182423252c5a58a3f2a4acd3171e52011c7e5895926371b242315319a5ce1fb42ca53179e52011c7e58077128e120c34e84650c124c0292dd25b20f6418c14d90729e533c5c7e58f29262314047e35307a60e3f242438fc6a60f01dc4a38fc7093a3f3a7d7c86710893eb67d7849d1f5920fe370883e860f0c1c9034f299e523d0a8abc3b307313ca68ab930725e6) (q (ReplayFast.packedGroup 6 0x4c4c6d954658d9e13242315463845a0f541ed822b03ca083c1ca5461879a0f7c173545f9b0a122c6cb545d854a36f2a2dc79f06f15166324942e8b7316e41cb428d84da0a32a2bc4490a5d344620284289a1f344428184ff1a1d344668885051c495156a2884d328a7514c14782a519a5514e6d7829919a15146a2882a7053636baa28cdbd051e376aa27c2a71a2509360d9824c9093168c4249268a6731bfc0419338a89b113422485c4a89745bc40854498cba1f340f085c6817718fc05d80b30c720f3c12241df83b2077c01a54478c8e0894460544585820c62a21c4190cba07848ea54418c8a191c654543f8832073412b543d8cba073c12c543b8cba073c8ea54398832077412b5437a31e19baa1ac671025e21c64388928a867023c09954318c5e18a42e3542f84a250b68d0866ca85717cca06542992ea451420693f504a21ca406d852ea5831964960852ea84f156c32c84750bde49342e294258f5a06b492754238c8e192461d5421a21a3bf4246911aa83f121c24f8edca83b03ec23f8528a83702fc06d814aa11b15442ea857ca0d71f1c9214eb5831e0dea18dceb5211a0a84835431786360f4c18b54198cb207242ff85c6a82f064494553f187fa4fc2a0ac1010e82504e1978318a82320ac976540f9062501e39f9406a81b06442c9540ba5d60c52a04c8d10c35501e20f8826a80b18f48ad540392f6206a89dd13b10355006307938aa7d720ec9f553ff817e08fa9fec56302c54fee02480a4a7d30eec9f453f98c3e171a9fbd2af12960e529eed3dd12d94fd6206864f10394fce27880bca7e3063c11f539382ca4e4a3c5c78b0acd46a606d91a8a7df0edc21a53ed906e4dda9f5c5410c1e1a2290fc3f9243d46664179198a7d30fe421a53e78caa20b434253e58c7a4f529f1c54502994f7e2a293dea7c320ac8cc53df8e82040429553dd91fe15f29e1c4f127854f6e4258912a7b31c9c39286b2a7af101c40d4969874225a29eac835248d4f4e30793d1906a4f3e2a08688a79b18ec9e5c60106fd4f261f88799101d4e861ff80d5047e06040c693510c42025401a9217274204e405e53c581a64f129e3c2bb065204043a5841f06314f160668034a78703dc05e53c1867a0de29dfd15d101d4ef64798970a77721bc40753b98f5a06b41cc53b7884e4ed68ae8810a71720d49c553b3832e16521aec3f106ba203a9d8c6d308c54ebe32985410d054e961ff93a4a75b1d0418a53ab8abe058a9d4c29321314e9e44c8900a74b18f49a853a181aa08fc9d082e6a7474e7c17053a185c206349cfc6d104fd4e761f9939b8e3e20429ccc18f06f14d7e193935ea72f156c2e2539588fa1aca9c9c78f06f14e46199938f906e4e361dd80aaa717150c344538982ca0dea9c3c19706f14e1603d8034a707194c342537b8c7a4dea9c0c837086d4dfe4b888c50cd14df61db80aaa6f720ec92353798cae45529bbc40f26eb0ec421a53738816103460f5371881a206c9b7d14304a146060b7915e86bb46041ae536d87b20b8a9b5c3d305c54da60ce842ea6cf46bc2c8536591e625f29b1c8ff0af14d8632885f70d094d7e2088436a6ab4d54284535d82f208ca9adc6010c761a129acc0fd06314d5e44481fca6ab23bc44a53538096029a9a8c0d5048922264488888a69f015c97c513f881e0ea489f534d835a4d2e3d68396a69318f41225347881e0ebc21a534590da22829a1c207245546260fc8573008a462422b5341a5e6131c0ea80a6a5e7131c979533f8d9224c28a7c079229d3c562bb8f14862301ec18847b7809e1edc0d4917525114c8e36b9322a62b015498a533d8cba453299dc05102911ede02787b6a6731b5c02c9212a66f458c8e2533580aa0dbc1ff9236a667015436a837304fd4cc648285aca65f014c230532d8dae4cae02c91b4a65318e40ae8566a64f056c1b481a6a64b0dac13f532380b211922dbc5b70b6618e2990c58910854c5e02c9280a2a7015c8a953098d924c22958c51f25614c56365931386d209fa988c97310254c3e19e8396850f0a1c42d530d80fe4a02180c2cf06021a74985c27f06c20b141c283e4a61312e42315305858a0f92981c6e700c600dc0918471240a024a980c4db0096496297ec8ff11ed4bee36a827e85ab0b5405252f7867a105c1cb52f58c3a171a972c3fb22e54b3e0e48162a58b071c90b52c3809601d494052218ab64882959c57308ad4aae10380a0a54b16942478472a52b012c17252818de61b2c909d1c522c609fa8fec6d704fd46161e982e6a11f07b4845c58d0b4a212642488e2a0ff054c057803f20fd4216039820b014141fe22092c30b1941d602680a49f9301d40504f998cb2170a7b0c077098e02927afc66123a93d7602684d301493d6e0ad92e524550c4618891689eaf00d40eb81109e5b10641cb4f1782a607ac0dc458d80d61632001c0031e8524ee33688c1123d24d6034927f05f24a32478c15b236d22ae19e83748e8b1bf48e24695868a15722f2c2c30d65163e313862f0a5514ee4a1800c81d718b431b8526801b0be4397400381d6000c034800d090a3f3426d84d11f9e3f1c37086bb24c611c216ac6110141070e03a91fc81df163c8da40eb800601a47e5846901d601d400684850b9e14ec22784dd0de6471417682d503860e241c38d6b1fae4c3493480ef11c6) (ReplayFast.packedGroup 6 0x216c0498485092e252c72348658b4e07c402f91f310ca21ec93d8e4729060bb41828d1f255a06fa689c05b19a61b8c089836d1a3e33ae08a82d91a251b8e1568d6c8c4b016c16986e30c4a3482371ccdb0dc633aa67fc2d319fe016c69a8cdb0dc61d846754d3599fe34d43b08d209a6b016c3b0862499ff1d9c02d82d30fee18dc3168cd31b3e47ac316863723da334e67f8cd319d534a602781469a3f34a41568d1e9a6735841568d509a47016c6664d219c2a0ab46da4625856a189267fccff1bb60a4c6de4cff85420ab46d74cd399a60a5466846e385560ad4668462599d60aa46de438b83aa08721b6c22f04560c14088405b87161d841b68d7100ea016c6ba894705be38ca1b6c05b1af20a5c148836c8717016c6bc8d9705560ac41b6cd6d05a635d202dc3b30c6e18b402d862506da01c403a807700e6354c6ab829b19fd0db6312805b045a08ac4a38047014e0b7c3718d4d03ca0e2c1b646e38dc60e1c6a88d57054e358267fcd611ba614ba66fc1390a4d1896169805b1a9a0e1c6b687610c490db63168633098e136c2e1405b80b6011c67f405b86da016c4928cfe81d7068c1be405b80ee0db448d805b01d518966b882951b2d0db602d8d331a42189402d81ad0c5a18cc05380a119be04d469186e3098e136c2e2836d1a6a000c147946d1bed348e31b822d0c5a08bc13694769a43189402d8d33014e348c1368d209a6718dc31691ee8dc751443714d2189a65154371cdfb28e63702312c05b0c6e18b416982df23de251a02dc05b0282050c4a380750ebe51e202dcd03035a18b431286330152028424284d709b2130402d807100ea17141b685931a6a34cc16982df0dc638b46a18e47292e396a371c2650dc60a6c6908d091bee37c483f8d389a6718cc31285930c5a06b42e28d331b6e36e4a4b8dbb052a396a6dcce47052a36e26dbcdb7052a38b2699cd43052a34ca69ac6330c4a164c31681ad0b8a375c6e68dc91a6a525e2d2857303da2f22992c6d5264952563fb8378a9270f7c1e68229045e524606c805105c5523e2468470a60f0504983548d845a08bc1368083006947ae8f5852aa91718142724d9f860a01ec8f58d9e998308b41178cc0a9134c9413f948586d21652a32c7410631517e32782509b3f18dc31694830a4933fe67f87651b5533fe67f945f1b3d4a9e1f988109bdb451c2144d9f928e01f431b862d0a4a251c03d8071199a1d7ca304d059bf612646f84cffa8be4a9c3b3875f0a7a33fc2a28947003234146668d9f1b2d341668180770152085c6824d9f894a12b41598ded28ca37da67fc3df07aa0c646ba8d1d19fe367c6cb829b126a35c46c294838106470a953d45f254d51e66ba8d97053635c2a30d4611b820acc6ed546185320a846fd545f8e9e36aa953c6370c5a14aa6e2c2af1b89374e01380290dda374a4b2c96502fd4a3e3e285c29c1f251c6ba8cff022e048468e8071199934167078d05091612847214e0f9c4238b424a8e289a0b383c7234d038d9e01342668462928f340c6ba894704d609b4a284947928e4a3c0258d05291235d2947cd05128e35d4116822f006a0ac415392a701421a8494752a79a0a35d4117822d006a1a8466f89470a960a9c15880a7251f35b46bc83ab04fd3956a2f8d7e9c1f122472d4d059b2e340ea418cdfa8c24a9c66f8d030e9a3952681c94719be35d4a308d030da2012c13f82b1075a383a681ccdf28f235d266fc9471a0a09b469194852916337c248849d1c41337ea4594851a0a4a9c37c91c505da35d468181250e52251c1368d23050252347108cdf0dc201a4947548d8a02340aa45cd75290a34144a3826d045a08bc2248035009652261538d6ca90b5184682894704da348c953874d1a0614047164d03a54e5184681874d1a25340e6ba8d05254e0c444a3826d0c6e08b4316822f1a06012ca3bc0350892149a681c2a71a05513e02481a8a54f4a9c4a38d0504da35d4116822f289e3954a3b8449006a012ca3cc2a71f95513e4a38d0504da18dc116862d045e513c0259478a89f35d44a38d05254e09b4691944f0a0238b41538db6a8f300d4a29c4490a49513ea278d02a54f18dc4a38d0507be18b41ea86f3238a0c6429283d507b64bcc26392a719cb0ecc0ea8ce49c6735b41518d789a0b35d4a308d0528a21d746d54d23845a08bc223804d006934166c58cff045e08b48d985011afd3306135804b0069251ea308d7528f252144a38cc10e9a51da66fce331a460c446e44cc19a2633ac72a822d045e140471691b328b9251ea3c8d97198218b43198cdf070e1fdc1c485c70e26251a66fd46119be35d41578d7899cb1f341cb4cdf8eba33da660cd05290a33946608d75045a08bca2991b30a02337a6e9c6c707b618cc38c86b30fda1f843c64d05a90a35d4116822f0532514c6828dd3236614046e45487855e3852a42d4791b2e520e3af9460a90318dc316852ea8ff0a941578db4a8fb47cc2ce8472a51f02bc947547b937e17444db54799aea0acc66654778c6e18b42924935815e045c49a447380c611caa3ac719241551ce14a8db2a8e314fc0a7546f888e1124271546d8b9e08b43128633045e37b41b68d390b2615cc0f689f313de00d21b6c22d0452189431981a306da0682a35c22d045616ec0f2546980c2017c6e083871aad519e15a82ad1bd2)))) (q (q (ReplayFast.packedGroup 6 0x18cc905803303c9533e8b6842aa99b07346e054cba28e10aaa64d14704a1531e2018405184953160ef91d4a98717ec39d54c1872a52fe37c94bd80fe4712a5dc325200952e61ec83cb07be1792a5bc3d907960ddaa5ac103006952ce0c18034a8af112ca2b54b186821e32a57cb89295b0e9c7f851d186821e7c8e854ab8c221ffaa54c3250855529e277871ca94b0cfc01a54a38f4a1fea42ac855119d3d3e31785249e8b40d47e582951fc13d0e7a28f43052a3d3aa50c05309cd527e0c7837c8bcb45d42f283e4a93b45b4216549b8836209a8f2d1e51e323fdc08c8f46a93320ac691549782463c62a47c34107c95236223844909b9521e07282508f5311643d486d8a7274e4c1be54538896514aa40c27b05c951fe4159004a8f324dc8f9927ea8ef451c212547380a646d21b0c36107c951b63318421105151ae0ce8246a8d30c8c4864df78c7e37daa33d4512559518e4688428a81b181ca0654618c9a0942a2ec40504a151564488d12a8a320ac83552ada55a325aa25c41907c950ae15f871ca8330c9421653a187fa38ca9b8c1970b2d4ab665583ed075a4ab438f9371102225c44b9889711a20c9421683a717a60cf48c08d1318314dc619293a0a55b32ac1d692ad26e232ac1928bd3074e10b4465888b119a22bc464808b07f64e1619e8dd306f20ddc60c8165033a09cc10281fd197a0adc2ea81ad05024a5c65f5371a55a1c4c30887ff064a0cf48c08c1907da0fec6e98377119209ec2159385080a08ac62752ad864a1c4c1f687a50f3e4d444b988d1085a24342158c79080210149568c4f0fa60cf49b88396a7670e9c216538587f62c2c583833d268a4e1440488c922c6243463c53a187da2c2c58387a50f3e4d444b988d1121a10ac63c8401080a313c115833d273220248b153998d664d141458394a7270f641745385a302374c60c5371839a4da61d38bd2a6a31e3c40753458f821f2c35953438e661ce43594f2d867a3cb2956cb0b160e1cd4956530387fa10ba970c6590a554ace1fd832b04f60aec17152ad8a7a1dc239dc4750b911cd639a873b0d654a9619284249af336e49d0417f8ca635e2021c04302fd336e2568cda8c5b128c31640bb845202ea93ec3ed289549b6369845e9b7b18fc6de52158dba14b28f7c063291d47b62b19418a3d7156ca15424d8c9a09328d6c64f26e146061fe9398a1130fbc8c0507f89264c0a78ac06b254939be02292b29173111445c48b7888a22da45fc445117d1566222855890b309a442c433b84d20cea423c269108d22ce13488b29baf193c6eb47c38cbe1f0a66bc07719ad396e040946a9ca3128c9364e47808a3c52721c073268538fe1ff93509c6718fc9b4491980d62462373c6e705f21c5439749178456245a716c3f9048537063308dc081df1b4c0774e2588925232710c4d32111252e041894a9c0f10348a289751c0d3856209943a9c0f193c6eb824f0f5a06b42e34dfba35e4a141704df7885e0914059919e9be3066c1234de987da203c6edc64f12ce25cc8a2897511a209449fa82f91219375e206881a9ba70fcc448914922be4e4c9774dcd82e237261f9915e9b8b195420d88249b831074087825e9b7f191c3364dbd833a36ee3d385949b7303549f84db7923a19b26dac7c7072d36ce322866c9b3f1cfc41591e09b3707844934d9784a24d140984d798a8214ac310868092cb02bc01f89649ae319340d9824e9adb03fc0a34d618bb219c26abc6611aa703fc8a64d518cda350e8e5881a9a73198c21088249a6b1e9c9d94d33839a10641c94d238e7a4782690c315063202cc9c2482187f64db41bb47c38e8e1f0c4104d1f87e608e2689c0c50471208e20f873f104534263cf86b29a0b1f0c93e4cff8842198c8f088250e6e49f267bc42125c133ae20c91d482ff15d41ac817e99b71aec795926c99af130498340ef80ae03ba669c4c7211111c6116822f08e1334604085bb28c5239e4738e431c7e126c71048e791ce38a42478e2491cf12242438e5090cb35fc6c884891b091b8e36780530c0a46d231bc1350a4d18ce01492148c5b07dc8d646258c4a2c4c0b88b248c4b05e40b98b0c88e309ac028803480b74634408403b9b3600ec02d8d2328c2189416f89470106016c691862505be251ca30807b08e118963128dfb055a36ca312c2b328b911c669186370c5a14bc38c805b07b618cca308625070e11c415982a51b7a1b4416f894700520064905827f06d60e243c646c7890a46ba238c05b0c4a34146ab8df11bf651a415686e11b6611c436882df11ce251c7078d0910c2006401b809328ce07a469c46258c4a0ad41598de88c4b521c6fd405b8e9a189416f894700b6333436386e300f6020ca4046c78fc21b1c02d862505be33344a3807f0dc6374c4a380810c6e18b403c852e8d8f189416f894700321b1c13f83ad07aa0f6c1cb46e38dc637146e046e385320a746f4462580b61b8c66b8cd100b60a8c3128cda8dc71b8c6d9947f0fe636fa371c2a9054a37a43f98e068077366c3b0803a8c4b1fcc67b403b9b360b4c01d8d2286db01ec1b6403b80b6334c371886500f6347c6758cff0c4a016c66983871a661b8c72d88650106391c2d284971b7a00ec0f8805f2539219667f862500b6334c1c38d330dc636f401d8e5b03e2017c3168633071239bc2e38d1310ca) (q (ReplayFast.packedGroup 6 0x54066f58dc3053a3362a7cd1e924460b9aa33c475258b19642924d7587b20b821b6ce3306da519c1fd843118c62b1c08983211aee35d419e83e5258a0e5c37e91c500f650e47a380e518714b167f8833d00fe47143798ffb05560ad47e18e9904f24b14a9854ef856a3feaa33c3fb0862519c63154d7808e028aa33c3fb08622b1c08983211aee3fc46ba8fdb053a0cf41c98e9900e654c40e394ee86db0eb41b64f4f8cb23d3a9abc6fd29f14c1603880a1003604422b3c5670c71479e6b98d7b053e36628dfd1bf05520a747e051bf9d2e0a4474a51a7a34e0a7c14e8ea4a34f3f9415a8e9686db0ccc1b64ccd87e64d5c8af4cc186c60f921b6ce3307f60d240898c63260a30e420480e523ce330419e8ccd234e300c1b691bf29ae521a8dfc11328ce32ac64e8805011e46fa8d3c3fb0452063c1ba82d1058a469a666c33d29062b1c03a91c50dfa0e5c0e381d5041a329c1b694ef1b4e364c2d18d86998338cc98291e718c630e4072840915862b1c19e839507261eb40d681d1038e07541258ca7114619344be8cc1199a207c39494fb268a1c9415f94a6999b0cf47198ac70692519c6558c9d100a023c66694ee9983074419e8e3315862b1c1fd820706ea09ec6609500a3cf318c61c80e507f6044c5de808b23ce0db419e9549199e46fe8df8e82a3cf0fec19e83932a62333c7418ccd07ca01e48f3553187f601cca9880a0a60b4c1419e954b839a552c69955478a6a327284fd09f1d8e0aa483851e18cc247548f0914ca60b38cc0898bbd0116551c19e93052a970e5c37e91c500f6095a982c33d2a9208ac1fd81dd2382333c9829240aa930fec7e4953184f254c2aa3ce3304562b0c56383fb067a0e54a7f94fb268934761fd827903320dd21b6c36d1a39551619e87c70729550e2ff8220aa83011c170553f821e0c4a707c1131c1e458a8dfd1bf07c953be1fd83e529de064c90b553d80f247a28a1c2bb062645fc06d87292286517aa9cc28b0629450e8a193f49c67108c71948198e522062a79c5cf04094e6e2e787fea6d30eb47f852b3883a4582956c727256538ce19283ed1c660cac15d92ad04520feca799539073e4da4203953b08564e64464826b22924e6aa9dc3a713f94da69f09368aa7338cc19592ad0452458c1d68deaa7374e6c17151a5883a4692a9bc0d705c116c62ea85b0a8d71f340f08396a6a306b48ea51d18a6a04c2719c3ed255a0feca79832523a2101c21588c9119a232c8a488af111638cc9a883ad067a0fb45d38c7101160e9c407878f06ee0de41398165056e07f41028281035a175494b8c74a6a30eb41fd83ed080e10ac465888b119a22bc4649149118e25d48a2833d290e4d441bb837904d609cc13c8165030e51ac04583a7056e07f414081ad07324a5c1c987ad0832206c3258c4aa8d727f45cc922f12c14e1631f946aa3a30cf419294f30692044ca3380a9075a53ec9c28a7918f2106c3e394eb105647429c2c3fb29e64e128e8d1d1072a1cc4905538588060fb421588c9119a232c457888b270a0e9ca288bd2a70b45241d6953701163b9c4159351270954de5e98bc51056023c77355358a062042a99d2e70b8954160478e9aa55b0c949564e0f8076383ca57c71f29254e6619e94fb22c6201c9cc52adaa0a0eb4956833d080e53cc1fd83ed0856231c46491452292374c9a88b8917de0ddca4394af058a2f841d3822b083235ec1f2553180920dd2a97c33f02b60dd2956d451075a53cc1a4811317a64ab4a9780a9074e3a6aa97cbd3255a023465b552d87da203aa95c7d1105154a639e8828a34b1d048d2552787a20cfc917914c8e7706b439d5399867a458c20b88092731549620b8318aa4719644a555218f4e065c1bd4d09a9da34241bd551f8e2613928f0c1c5245d33fe8f0873119fd3d3e7a785c4aa3b11d426f54cfa99e344a8e4c7ad2391546e39e8826aa330fac68954f3877253caa8bc07100f2086aa8ad46312fd544e23a8528aa2306b41c9550f9bae54368a1824ea69b375c9a6824eaa172324215550984e25292a79c32529e54566145917e922f0fec20e93f122b2033c06b861d0c46245ca728034a3534fd48d4945e9b83073c6e054f3a9e654161958d772a09541e8be8d1eaa0b35d48b154f980f64712a79c33d28a253cc8c0878f064a0fb4a7c8407277f4efc21554f987da31e49df890ca9e751441f694f318f22fbc20394f8a9e75144a7955038bfe0e64a419290aa034d14a7fc809057e0f92a7dc3fb04f61e941bb54f388060c8c1fd833d07da10ac46388c9228a25d46e98c1929fe53cca7d54ff867a106469981cd072e1eb437e881b0c86097c08591c4a90f193ca4354fd8e521dd2a54c8c7295152ae38994aaa9f7517c5f052e983964ba2a7cd4a929ef515446454f580e20292a79cbe101ca2fbaa78d4cf22bd53be1fd83e506ea09e490b54ed84f61e941bd54eb90562132917c10b245d209e32f8826a9d317cc2ad9248a9cf102412852b9821a4ae2a72c22d067e4582a6fc3f329be457aa71c5fd044152d608494b4a9c309e40c9837aa8c303942049460a9bf45f497754dd84f24862a6dc2e90eca0b82a6cc3fb0e4e09ec17454d79ba62272a6ac66322a9534e468890ca9a3061c0cc8034a947106c19e87131056474442687c72946200497687310e6e34e41ca83970c22) (ReplayFast.packedGroup 6 0x4d42b36c7a7270d531632e94c49be318fc1ff80d71be159ae14a8efcacd303946cb54878816521ab33c3f726ed58c60b79630abeb105cafa5595ab2a093ab12c40f2c49599632c8e06acc7073410e566187da20423dfc7bf0ac2170ab2fc78f0ff159763df87c927b141869179061006947e637d91f8acb714d4099508d82e642322f5c3f90bd55966046812aacaf0fc44095655803600ac0d3549d87465274844565384fe0b92b28d5eb1139593e7e295e7abce457ab26c02d004e0442b10c7c52c41592e38f82e49053197c3598d050e8e20a2b24d5ad072d591e02781a0abe70c9c20883f72be559161a28394ac871d043b952df8c3a4b7ab20c4072b6d58fe26080a28acb15943c6563d8fb61f9c3c6563bac522072b1cc6dd19b558de015801d01b158d68a289752351533e3cc817306b907061f594ce837b070400481bcac671dec28d8772ac2b457c97781652c2958c60b98c10ac5f57948be93c8ac530fccb14562d87464ea4844562ba2fa22c2b14c97912fe589eaf59462ac4b0ec42195623808e0362b10c5f124b957e6afc88c6ac3f182410f561d8c9a32faa95c41b2a55586e37886b2ac330f241cb561788361f1c4178824ac2b1e3c8a542018402224aaf5c3f32bd5584e0b48175109d53ce04294f2ac231014212560f880a10aab06c2e12c171b44afb560985120c4ab03c38d0625581615d91732c070b8cb00c0512bff1b2c13f55fd868a57ee3ce855cabf34514a2f55f7809609faafad14512ea4d341ec91a8abe70aec8bd8979113a46a2af8c71f0ef557be0b78cccabdb4514a3055038f9a0754a81525f83aa196492f55eb912245248af95e986ae4bbaaf3c35925dd57961f7817922bd45ee1f98891229245ea8d4c40d2351578e02481a0a2f7347c8bd8810abc3381c4474f8986b23e22aefc2ad21fd47f602c91fc86b7224c45d835aabbb007401280a0abb71e8c359531187e64c4468f55d985ce0b8caebc05125f55756016801f01b1574e22684470b215746028804f06e9573e08e8e98ab9b11f43805593ab26231aae5c1711d1157263309166ab8f0de402a8376ab8b193c206824eab87011c4ac545f881a517aae0c61109cd56fe196913ea7131e3c9c455bd8f5a52aaaddc4752a671964a9955b98e52036c18b55b7aa2a2072adac2c127e556ce137826d0629511695c9444ab6313bc910536fa7ea1034327936eaa3f1844a8f55af8e524fd2ad6c1dd03ae00d2a22c317288a0a2401a548f900e523aad5c04f00a20deaad4cea51d2e0a5474a55a78ac618e2ad2c89f0403222c10055a384d609c41bb53958a5614a42779394a8d71064a3555978f4e18fcacb534d8c9e10348a28975269956861ba86d506f1567e3d685ccab3b13c429755278cc2549aacdc3fd03320dec028823eab330cf4a255597833a452aacac89f111607f2ac9c9751bad53de1f594f72b23101c215558f83160de2419c4151065452e2f8914aab1b0fd49bb558b811607f2ac4c6112b0f1c4c4015585a2ba4bbaac1c893111607faac0d4830a5155fe3309154aafb225c4be557b85564262988c899262155e619e955926ae0e5aabbc4090816313aabac53d2a3d55ce75d8ead05563b0aab8c6310c46164a419c8332a35469e8d38e9b1fba0a8480753a9a2da10a2444c889040941e69118019243141860e589269d5f3abc83c93a91da53abe75782a1055a4182ab7d0852a9a01d41ce556d87d655ae0b8915eaad30b441ba556787b20d941715565864a0c846314eaf9d5e0a5475c555b82e24232a9bc3fb04f254daaa0c3fb04f25502a87c0210066068aa82c41308690db6327840d067a0e54aac87ad035a543a140c36d082e0a02719c0cf017922c61f98d1291430abc159829921350a061b6841b05010bfe3d391b485030db4a8283852a0a0a04719953f1956318c1b684010226520c1908419187203943279487071e2284aad88b1177a0bfc04587291b2e14c4294807b022248c400d86590142329cab1c1b31d19556ea828e332a7e32ac631836d080230e40729487071e2274450889110da5594ab18218aa0b0eb41b684192a0954c69178926aa0b556c18e8e332a7e32ac631836d08020f4c1e8811318720394a43889d1142228c436897d2a0a2ef40458129017e5364ab383992a623a6c8d3876b1d55559e3278ac3158e1eb440f87290f821f2c3a5550591220db41e88e3307f6558ca82956582ca063c6e48c02aa0b0de411186110fd632748d39504aac70db41e88e3307f6021409480bf27e2374c601556188ee14a2aadc3ad1c6654fc655836d18c6100408983211fe23f6c14e829f08323a647fd8c3901ca193ca438d971e8e2284038886d1eba04a42808ff2aa7f0edc4bbc33312ed383e2b087bf0f3e52c23a5d3d9294e1aca1b6d5610e9638ccaad8ac3158e0db414592ad1c1d1d2e719955b06da55848bf953f18721d2c8a18caaaa7f0db4ab082bb2a7d5436206864f2a1a4fd2ab0c32b06d9383e707880710121acaaafc5ff0b9155762458ef2aab70edcaad5143881a450aaadd17906d9556619e839286db0eb41b6555781b20b82aaad1d500f24532aa9c3fb0332035c11f555181425534024823eaa9f3f6c7a382fd1ffd553602380a09ed3552466e82b119d93d9630e86210a5d3a167428f691ec9552666c8deb056a37f27b4c2b51ed1))) (q (ReplayFast.packedGroup 6 0x88c03c818f292253e212dd57f021b20dc1fd8567075a096c4f3810d0ec653bc18687db294a52441148f6922c55296a7c933780f201ec1cc430da1fa53bc1fd96a12e0a0aeca4882e304524cdcab383732606188c1f2830d234d4cde1148da39b46458a086c3ad13ce20dc12d856701b653bc08685cf2dea3a841599034821b279c3ba871f0076159c1d6883704b653bcb848fff021a041c8d392411ed20c3499b86a72949279e41b825b075a159c3b487d90fca1d743f889e7104209e4b8394912e13036cb829702ae0f036c11497032e0a043408396d528a618ac8b156e58a6626ba12dc3ad106e159c332810f04b61da4a7796c52dca5924b504745a38a469a12dc10b020a043c33083ad0ace1994a29825b0e8a5926a2186128e8b1d143e98365a48209ac13c8365083259223a2c7ff0e8a469a12dc10b020a1c243ec87e50eba208413c96d504b55c16b6296e58bc6177458c832117453da67b482af0566385a760d6e51d813ae6a68842e9143228475c5703adea40caa48c3fb020e0aeca4892e49fc73f8c7fc570187d608e2ac8d5912222123488f56ff84de0b8ab7ec48b1de9564624c84a5220926ce1f69590935b26b42ee89b2adf7112437f894b1c1e1aca7ffc26b2481279e7fb8e991ffe400c8008ff91fe23ff425486e50d7e1df40fd871513d62f044f389110ba224543dc56f98bc6177458c56f58a6e5bd2b7bc53316d95bd62998b39285e2d72b79d00b055e3a82b78cb150bbe2d7ab1cc5d716353fee74c8ffb05423f6a6d1cda11b32333c6c096391b455bbe32391d8addb1c7c01d433f8ac60cfab75c745261d5ba68059035056a3a82b73c32529df3fc4a778e98a1fb46bc22f88430da60dea770cee1055e0ac47804ee19dc20acc87e56d385625b4ab72c299056642ba760cec105363c02b71c93f08c15b8660280c516c95b7e60985df17155b76b6e8bb90bb23282b6ec5df0ba22eeab6dc407277d159e29e85672aea1c4c3fa87e709c20fec996833d06ed5b66323840707da47629c9c0592725559e1fd9566adaf2d04a178b6484b70fec082950929f60de40d1856504b5159e2b3832b2d4f520c1d696a684b7096c0d183d300621d2ab53c76b234d525e58785df167535463238d50927f0ff40cc8053047d159e290851f0a7a1994b53893f0c221c4c27387750d9e1c7c01d856723694266a4b909891432284b69829b05623aeab69c8a11d860a5c771493fad4e11dc290851f089214f433287130eea1c7c01d8567127e139c3fa87db0fce0cf4b6983c705ba0dec8f18396ada70ddc1bc94fb0e4a09ac0d185650d6524fe29e8713127e1dd22b3c4750a7a5b4c3fa87e70ace0fecae34567803a19042b356d38e26139c1fd801d0c82159c02c80572da61fa41be56d3803a015c02c864106ea159e1ee83410acd5a9eb53818f0c220ee411156a788ea01f422496d32d4e1fd43ed87e72daa00ac082810703ca520c1cc56d587fa54241bc837704d65342b53d6d30a7a1c4cb538774ada75b4c3fa87e72b355b4e0cc83fd0a7a1c4c3ba84e728e608fab68c3ed1a215b3e4588bd8a59f118c00f86b2867f0cfc9674fe39d460a647f156cd85ca0b8c90e83d92ba15b1e8d796c6ad973d1c08d811f1d4141ee338892911a2247c448891d228a036c00d94f52d925aa483d8ffb1d320ad421656c98c9209441de840508122f9c6898b44ad8f164c1b985908f43514c27384770b0a1d2c3d083788037006c00c8110ad8b5b14192832118b95b165ae831f168d5b0e32f946d08424abc8ea56c187f60de2b5fd119224e126477d5287a50e1492b5ed03f0dc240a2a52c3fb059a09e4a5254738d9e51caa59c0492966029ab5dc11b022e39eaae7c50d0b6e11fca498946aae701dca1ac04b014946868d0824e9e8f3d1cae78ff6a85b1924a16824e86cf012ca7a436186ce0d821cdc805067a0e6a965c3fb259541ee59b8bd9018a50d2834d0692d7641ec14a82ad2ae55aee83482b5053e55ca83dceb10542418a834d06920f60a441549572a0f7426c1498ee2a0d341ec834829d1d655ae60c98183245d4e4e1fd805300ae4e4aa4bd4971e3a04847505497824a049c73d50999fee525c74c4eb9ad72424c84c82b51d715ae6b5c8ed3053e3b22b5cc2a1053a42f2b5bc6b32b6659cab5ad32d06f9556603c807b2ab13f0e1488fc2ad670ff41149175294b52941f256b185f20bd47f456af918a19ba8aed15d08595ab6324866ead570fb421453bf87da4efab54d6ab064a5aa2b55cb33063e2cdab54c321183950d629b9434ad4f24fc27356a58c921014b51c66f23420942b50cea31ff20acc81f569f91460942b4ecded04a15a6e2049458ad33151406a814ea85f1924202942ead2f18bc29756958bbe2d9ab49c5e3011a14e425845ad8c8a16b28d4c975228a0aec194841723515a4631f8e3ead1f03fca1e55db8f3a576ab46c4191aad5a2e2038405189d5a2607f896aad0f10246b85685876202aab25c3f31122452468f8811017e592a6a9c6610826354ab41c55b1c0d5a060e88289073159fe0c88246a3d718fc8f55673ac9a59cc359567d8c7e164ab3dc0d7031a08fab3ccf191d3204547a3567780960282b3ac02b004a0442b39c633005e044228dc5230a361372b38c2710062009c0f2839ca6bb0fbc9ae566f844a089c5f053518cc2) (q (ReplayFast.packedGroup 6 0xde44b19399294e15740b28399072e1acc11a894b08021b6c0079459285a03945f681b316f9487632c94572baa56ac06c964d04f65adcace51f59122347c05f83fb05ce0f646e950e589061fd44d6810d0c2217fc87285292283252c45050e589061f6c3fa87e7106e26b42e7810d105614c43b18671123a247c49491451122234487290f3867a46041fd837902ca08241cb83d3082e0b9c05f823516462c9c873c31f1219439619e91810c12184487e85ff0b9e3c2c05f95d5292656ac06c83fb004600bc1bc939902ca082411a83991296471436d800f2d920394b738be6a1c7374c68f83d92281438620291f4a1830be4a2f4e87929614a2684c0e529cd26b63f8848290171124970847f25a1120e41b848306561d64086876f2d4e14a2241c3ad09061d443a0873910160884a5e88a090170eb4241875107f61d3c6d187410eae0434766880b135a4384969825b1da61e9c70788212ba609ec9a149ad8e82520c450480b9d4640cc81f8ff926ae12aca4195752d89120e1d683fb021a434c4d687630906088c1108193031e529490e448387f626b43b18da30a7a043486983ad1da2120c12d8ed3274246ec32c8e0f0f925934a2b827b0e95120e7688f0b09063d9485f880b27423a1a405c3fb1b4643f49b690c12dce5b72241c3fb1b46112440593a12376593496586fb04f6008cb5b8482901711241fd8da321fa202c78449ad875a043486985290eea1c9c8718d090446064c8da84e72d4226b47078f089a1304341d690d30eea438c2948ecd1a123b42871c7750e4e1c94294844907f61e9c8dd95a3268934263928449075a096c23b8d0909cd434e1fd87690eba434c2c78da308921bc438687d90fca5a52295c62b0c6a14aa869c76921a5438629e84e521a71d4429450c1a17e1964a2b96cc8b8b19642e249ad8a5211247668f09135a19649ca50bf8c4e5a5a7a5c08109053d1e37f86b29e1b19244478891228a247c128811f0cdd3c2eb3c96bb1d0604847884f099296469a76bc40d239d3b5697084829da7559c58b85d916d1096eb7c825a9d9b3d1cb658e83024e3d2a765c2ad052642a2764c82104f209ec1fd8da3089211e4764934306c615940d18035242e033c1734ec987f6368c410837904f65362743d6c72c992b7e9c9861310174db4b5b40f18a52558425b936d0e95003e4058adf001e03c41588eca81e33b6c2458edc801f3b4c7868f0b1e123a1c7778f071dee0be43be86bf0e2a10fc03486e71282252493b8869001e03c256fcadf05660ad425290b495bf2b7c1578e85a19612348694adfa1de1234879480bad8a3b24742880b1da63b5c76a8ecd155751e490a480b856a438487390cb21c6434c872877d087e1b0438a91ef11be49dc5358aab15be202c20196eea16f04344b04ec9a17a42fc76490c1216a42dc770d21524c247ba768cee121b63b4415a90baad9b383c2e187c90e955ade707847d0e954db63d2936cad2b52c43a55393a72611829b6c27b0db11d2e35982bf0e95342639383fb28e64cb48da936d00ae3422b26c3fb2d99592632391daac730fac8ed561f9dda5bf478053579d824d5a765cecb09163b32accc69d0905563e31786210b295526b57897c9a87350c33754ef89e2149aa6ec3d1078e0ddaa6cc341268552460c78222a6af3b4486d82a1212d4cde8eb842ca3d3141478e507b8f4e16627b4c15d0345147e14782a51d7d04360868759075a147a757c4e509c21f9c99688209b4709acb7f49e787f60b8ca6e82e68f431d6428fc751062222821b0c61109c9067e75783611bfa33641508dc2821b043428f876f0ec6067c9d094908a433da4aa4419f8a3e1dbc1d687690ec60fec0cf94f900f6228228fc10d033e0eb406d88370f4e41ec9d091e90eba1484a6c851e8a4356ac90c451f821a0eb483d819f106e4e848f4875d06561c7c01d8725255a0aec3d383fb01b64db4a6d82790a3e4be46d197028a3f0fec27289e70a3e14841e883d70f4147a61959490a0f720dc086819f075a4e848f4875d0eca41ec8dd9357114141ee06d85cf0c0a5bd483d51e9a66e1dac1d691e900f6469a8f4c10d075a067c41b93370ed6036c8f494d98b9e1814a7751e9a3d2529c00d93a124325364088802f2c9a4d148dd5337833e0eb41fd877529f21f6499b55678bc658e2a93c62b0c6a14923a2c65928a5067e1d6810d0cc2043c08587a7033e1a9ca2987690e89067e1fd956706ee0dec138819f2a4d559e1fd810b020a09ac13c922f2a12563aa9ec1972c3d4e161fe9384a6db09ac13794daa597036413c936d2ba1279e272946f00fa11dc8f4948f2d6d159e13591f086e711dc3804365894a442a186c22b2b31043606d8567106e04343b5876f06560eb418689e72a7a0884111807925960dcc1b249e781b6279ca9ec5cf29df5bd4b7449e786ca59d48d3924100f6520c1b992312dd2196429b853303ca3e8c58b43658ffe4d5c8d3430d8cc245542b386652c9204343b7866128a604141d6832b0ed6469c9ab83650ffd096eb4a8b16821b20dc2b3810d0772096c4f394ef0a621d8c18685cf0fce54f4a48907aaa7b0cf48c0430d87f60c32a77c10d0772096c4f388370ace036ca9e85cf29de5bd4b79553d87720fec11082232a7a063c0c9921929b652961b987ff072222824f3c3b907f61d743f8830d8442) (ReplayFast.packedGroup 6 0x39042458e26ab47568c24584951c55568e72284a11c4556261039224a94b2024403826b088e1b5c35954358d761ae471b537580ea50d2892c3f9047d44862d186e90f71444ead482ad05423f02694c0491a51437e1ec9606a1630fdc9ba509f880a19248ed4f3b9192233c0d5c891229223140d592ee9e0b05c46e4918f2a413b661b595d68b3701cc024859a8e3b5624ada8ef88ddf121438687d50dde1f7c3ec8f3b0042006400f8ed900ae013484f94a5238a3c149a2875f0ea60b0c38e958f238d427e3ec959b1e763b6402687e100b2427a782cf0521624484249912aa163125c254911c9e0b3c1477f848f1df1427e84f829d05223ada76cc7df0fb23b6488990a50f9a4bca852d125223a442424d91209db33cec76c80470eda1d7c94a4ed9890a1db4acd87df0fb2562476c4f3b8e1a12143ec87df1e76568c889876d2b3656ac76cced92b6a529485284a321620a6486f50a5a14a0a5c86655b5a212128c8904ed98eda566c3ec8ef91db20a5ca528ec6a227444c7788f0509363bfa889d1130952128c8875113a226127c89555ab890a118cac4d5891e0a123488955898912125c7784f3b8fbe1f64ad18f3b208a12248125125a24a444c243912aa24b11a424795889e77568c3ef87d91e7640c466b95aa9e77568c3ef87d92b6a44248908f3b093656243af8505224956d67b085452b461f7c3ec95aba08a409424d903cab471c342428462ab3b07c42d285e6a4231bac908559b8fb21f8480a5589a21e122488e55679f8a3f741498e9aaa8b0fb4a78553d8f9a1f1c65a55218ba236ca89dc4070c9644ec4d954f58c8e55249eb54e782860292a70c63b0b2153760b28596a9b3189c34054c5a9ea14ba6a1c6471a85529e03a91c4a94b1f344a554a387a610caa49c451204951e620994c4a703103c9c054578c7a091aa14c3bb106e56223ddcdc90f76093aa06d0890f7635c29fbd5f908594f8e32383ed080e19bc48e891f125225d48a488d127ae203c21487ad0f1e0e7c3ff5387867a0eac9c353dda3ae19c29abd3c90f324f72978c3ef22bd4b4603d91c09dab3b5429450c588163542742ce85094a126486252cb92aa1ee2943c3ad2a8948761d694a2a3eb18fca06413f827e570a8e6c3f92a09159608395b4868f0d1c2b243cd87be00ec38f83cd05cd3486ad98d20a1a7193ca144f5b80f23d6a7abc0791ead24ce21f89329bd3102c6f450a981024fda3a2c3ad0e8926b64d68c990bbe2eda4d6c5e30bba2ee2241c3eb09052376153828f21511d1600783350a8a237400783350e8a1d4439c874113591e8607f814c8e8b003c2a287a1066a053c1fd91cd0eba434c3ec87e50e12368c07f810101f647149e085450732056c0f28745278947360078545066a053c3ba82df2481454e3e685c2a1e7102c51c4ddb8806376a872c647239a19b285bc659250d3f8e776849d1e013c261bb915306e91e861dc87a095bf07549484821878e0e5a3d0cadf0f42208256fc8210eb22b7a410c00f066a2082757c3ed2471016e02d866c95bf4f8c0074821801e0fec1dc8adf1e121d7486987130e121f946d1810101f603dc8e294e12a06208475780351fc61c063808ad70ba22b4a784cadf001e0ee42a2814d020203ec07b814f0446034c0c1828d11413b260c9827906e93abe0c181c7043d2b7e00783b90a8a1f9c3f88775029a040407d814f05be0deca6e82092dd622824d6d1c5114120861dc81970f4e54f43998597038e46ca399c3b92a411c062eb85dd15d5120e9d48238867f060c19f410d9d9e0a4c84a40f18c8e19243228c4c801f043400787590ede163c24186650eca14a438087db0fce52c43fa84490ed61ccc1fd95a301e22b7a399c6050be23c22380c10d001e1d643b785290ed6120c3fa86110bfe3c22007c82107fa120c332810d001e1d443ab870127421fd43f395a30fb61ccc39c874f067a53ec4d684491d924d0c30985612c7926b63fa94fb25ce3abcb1e86130d66196422585269043003c3ab874f0e52120c2e790b7021a20ac76687f50aba19b448e891f12ea47d459893f51641202e072969a8e03003c3ab874f0906173c85b810d105620dc3f387f50fb63b342ae866d123e24a444888d121e5157632386491681003e24187e70fea003c1fe95a32b364e8487287db135a0434332855d0a524b7c2c7877508924c0ca5881871016184c23b93d88abb120c3f387f5001e0ff4ad193a121ca26b408686650a7a1d8c309865928ae15741228adf1ec91576086866521ca120c00793a10a7a1d8c3f387f52b361f6c4d686130cb2515c70783fd2b462084067827b15be5b543a592c100fe1c02007c4830fce1f6c086800f0b1e52c4872852b135a1dd429487f5067a15742fd92e10b7613bc1cc839704da5bec36894dc8abb0cf438f803b08920fec392872722c6568c1bc86b3290612049788398801f42dc41b90e509061f6c3fa87e7135a173c08686650a6214f43b18671123a247c8a28891067a003c1fd8da32c9a09e41bc855d0cb217c4a2b91e315be4b022aec16507f6157417380bf046a2c345968b2716423c2e2028d708abb0f4c975930f00fe48aa007c33d0906173c41b90e50a6219c448f88910ec614f43ed87f50fce26b4086882b0cca3c2c05f95d5292656ac06c921d07f6593413d8463004600ac01782bd0c26))))) (q (q (q (ReplayFast.packedGroup 6 0x24646638cc919ce0854993856902a134d66fa8473026e34d43fa8e729a6b018c374802b0d76489c72244738fea38ea132cdf51abe36043f786e9026e00ac6a78d35041e099435d84730ad24c9c7158cf31c8a24dc8f98e409c8b00ac3834e418dd247ba715c6bb0dd215dc383893723e647bc663447384ca1aec09b8d4f041e34d43f786e9088200ac311863102a2339c2cc84731c4f33cc6638f2b1c8d11ce9378e4128fa23520a8c02b0da20e1c002815119e5001635d877d0e0e24e48c9961b08ae00146774265826e353c1078d350fde1ba4220802b0c4618c47368ced0d861df471388d523e611cc2ce8e2b1c82166467386d1070e39a46ee826512561c5473587571ce539065e08613011615345b34e2b8ad215dc9938d449c4f1b0c0158e4724de35142b493269a9f366401586e90d761c1c49b91f31232353a6afc6e9026e00ac72e8e2b0d76389c6af92631231389e09b8e5d1bea350467482a1070e37626facdf51b2538462828d149beb1b1c6fa81370d761ba40158e27056a1c1c49b91f312323844b6385209c4f387c3b1876f1c3237ac29085050536135c6868dc702824dd2708cd351a9d37d67058e3b026e38bc3b782b11bdd340e6818dca9a83012c71586bb0dd200ac3118631087216447318707127224dc8c991f32c7a24646a08d5f06d256226eacddd053a385a6a5ccef0ece336269ac04b09ae4962695ce791c7658f46a54ce780aa4c4a3eace19056a33ba363c1371b3110ce3b38d9c86cf050c05441518542378a09bc713026d04f672888d523e647ba09bc151026e1db43b487090d9600ac4048807079e0f5c13586b306ce26bcb00808b13da0ee42198ab1064a382209bc6c7027a04dc1b3c3e1079e1d7c17341518ebe0d9c0a88cee86cf11a431a862b09b21d4c36083670a5d1b1e31584690ea637d2360c3e1079e34aa0a8cce10d8205443638cf50fb233e2363ccf319c21b2c234802b1012201c31586230c6209ac3d68cf90fe2164467485c30ae2168c6568aeb0e161aca0a8cce100564ccc3f58cc719d21fb43ea8cdd19ea168c8c4402b8d8e34d48fe8485264600ac0a88ce724d6361c66784971b2534d6015815119e3361c667848d1b01339e1e7862307ba18c43d394950b291b1e6cc81510056361c24c8cce8057054424283e1079e012c0158ce72bfe47f413f86d10d8e3924ad595a319e202a4695c1411a5533c603a8dcf042e0a7c70646c799ce47f402595ff005601d40a884850d8e375467881410152360424584891bfa397410b8d349bab054467391fd009657fc363802b00ea050c6ea848b1b3137562428e2f1b96568c9328d03853e382a673c02b00e218ac0a8863519ce149a363d5ab0d8d339e0a8848507c20f3c67380a90282050c6c38dd50916360468182e69bab05440158071005218ac4048635100e09ac6ea8d9899cf00ac038862b005205444048635100e09ac6738e111c9237563658dd50d653846015815100ea373c14f8e0d042e3842673c02b00ea339c24a848b1c820e7c14f83cf07ba37646e582131c4d39061e783dd1c22085c1098e0b1c4f161c1bc4e1182a2121431186312b46575c9918439290937d631a852e99cf00ac038862b02a218d46738d991bab1bb42974d359bba0a5c70b4ce7805600a4404880704d609ec359402b8096054424283e1079e029c052802b088e1a8413f8ce7260e050c1738d352b461d7c72e8e49091238ba69ac485014e0f3c1ee96a10fd6366469a848b1b0d34d62238d8099cf12141e783dd1c4e56acb5087eb1c921b1e71784871cad00ae242804b014a029c1f08635079e0f743638e41005634d467391fc8057121402580a50d8e00ac13593c50096121405381510c6a0f8405286c71c82389c10b925907ae02f409c80f519e25bac6ea8d81090e361a6eacdf51c220a5c6ea4e41a60e04ec05e46c78096121405380a507ba18c413580350d8e390469a930719e252cc0e381629a6b121402580a702a2188c3188e2723fa34d49914e4182a212140a191af1c4f389c7208e45090e394a720c49b09123902713ce231c4e123c7154cf187c20f3c13f86d105cd1b1e92c92a902c505460a886c71b01339e2c396a0998b581c13586d71e8e377414c8dfc89031d9c6f7415188922024403826b2b861acc240826b100e202422495c30d661bdc36d862b0c4618d41f191f91e8e054424e84a1094a1aec21f84852d4e33a46738cd519ea33c428b8cc505fa5adc132876719de1c54397894124ee1df4679829f0fde3372b63c76f19f15aee66a96b785363362b53c26b08923d1c1f083dd0c62012cab996a724b24aa40b18035278a4f0ab53ce53028637e414d8dd8ad434aa410b8378ab87054424e84a5089e12141eb83dd2d2a339cae1804b00ee029c92c82170b72384414f8dd4ad2f141466156958da2333cb3cc3e1079e55cc66b8d2b82860b9a0a8d6071b31019e1328349014e079c21f83e10c6a0f74318813b028234ac68a80bd00ce00d4a59815102c635144b292590ae63972b03c26b0d96581a2dcc5b912953d1e404880708923d1ab26c5a308d90016390800524ed4c9e02a9326ac7b122c723561b8d76129493756079012201c224961aabf30a7c6ef55c3ab8638ac24e8e52abaf384c24a8e0cab8712842538e26ab6b1f242e155abab56124424e8e22ab57) (ReplayFast.packedGroup 6 0x39121c4c001071237cc3b78e4e8867012c39486350c5653121c4c13d1aed00166c680670e3e04dc00284c12cf1001600282b319c100166c681370dba019c35b871f0056141421982b319863b646798f2b087e1b740158e47198e339c2408571000a33d414d838919a9120667484bd2d2910ce18e83918e06148209bc0011b0d019e00080671c961d8c727406784d61124b0381371c5e39a436887671e8e37f46ee829919da012c03b84c12ae6019c13f4137886604da09ec4c1028655ca09bc3e107ae04dc6bb829b1ae504de8d59482800304f409b80011012201c13586c707221b2c37686330d66008413f874d07c20f3c3aa82e709fe1d5401086231bfe14b41888ddf053233bc09a954d22b648621c8c13709fe14041c88e6905be34521c8c48107221b1a240c13709fe140416982d11a2d0e46240800108d218d43158527000211a4188862d00a21b546e182b3056233541c88dc68dab0144000846905420a6c14f8cd91bd60e460388135072259da316cd0b0536341a240c501026f000423484811c5e18b409b8e308c5b18b4363c4690002549a316c62d0e3e120471783e1079e1b1c3aa82e68d8f120471786cb04d6201c40486ed0d66008413f83111b9618cc1f0862305a237bc14c8ce1026a59dc8ad89e68c5b0004296c4690c6a48a2240c02b0dc21204692836b11ca24f43168def05a614b4718462d80560ac41598e0b19c210e4a1a870689031b8401584811bde0ac4159829b1c1633846e58439071250d471c8707126e47cc48c83871ab9120600084690902382c14f862c89031c0c000846909023384150862d9b960c44a934481809601c409c891b0723029410b84dc86d701a495d42658dda549a0a8d20b2a4d04f60008d8c826f1d34a93406d8e265232000c1510b9e04dc234802b100e0004271806d1c5e33b4031813d0daa4cccab88d450f5618b40fb857306d6087c4248e171ce20a741c88ddc827b04dc0368e2f000233b40a8802b1cda15c472888d511b247cc483927b2b3a39c46b183911bba0a7470b87dd1ce501b6370800102a200ac0368ce105420acc6e58def0eb61d9c71a8e31242a24dc8f9927b0b1a38e41c88d5c80db01b409b81510b9e00044038265027a1b54999836b2ae21eaa09ec13702a20004370806d04ca1aec015813d0da21d9c6738e270566336c701413d82a204dc00086e100da0994220802b027a120467982b31c0512062b88cdb19f21f740028cf4827b05443708001090239d409e8cee890300040a8875b2d8e1b8401584811dc239da240c6e119b5099629087670faa0b442828d0c80db04dc000839f056a0ac42908ce11a9600261689696800304dc00093330872366403680091a7a0ac469d876705a2351c2828cfc80db00ac09b8151000210e46cc86e11c16120414f82b11b9637bc1838e35242a24dc8f9858d1aba0e44b268e38801300ac09b8151000210e46cc86e111a623548f9800900da1f4c70f406dac9a3872004c02b026e0544025800125f60d246cc88d311aa47cc46c887703f24a8c00492ba800304dc6cc81510b9e18c43118591009600ac3709435000238dc036858d1ace09941c390851bc6050c14d8e0284cb00040a8802b0dc2173c31886230b2250d471b806d0b1a359c0258e1b053e0ac46f18e0307221d9c0a183071cea3f2446b8e7680db00ac46f88e5232624f47378d4900da386c14f82b11bc6380c3b383071cea485473b406d99ce099436886c080031b1c000806d107e1f744858e090536379a485c02b0dc205442c688df2326173c31886230b22050c1328d2a907f06b41eb83dd072501b636381510b9e18c4311859100da35cc14f8d7a80db012c0a8802b12162aac6aa806d053635640a182651a5a20fc4694aab809601cc10590850a7e029a485cd5d1b96421414d81431bdd000636381510b9e18c43118591155600042b885751aba34fc681820b264d00063638aab0c5611a40a885cf0c62170c3118591009604dc015939b1a36168c65680011aba152c84240018b4600ac664890b1212464c8f991fb000249a2664c62b08d2173c31885c3199233ea68dcd691bca421414d81431c0933ee025802b195a33ec2f34cc98b9e01cc6aa829b1ab21dbc3fc4aab87ae0f740d6839c8d8f0544a1a86e10b9e18c43118591005601d43638aab0b1a238c48a8cc90ae238e43be91209993169431584690b9e18c42e1804b0056422c67d8cac955718ac23481510b9e18c43118591286a1b1c2e18075009600ac55583871ad235742d18571195a332467dc1e70a960282664c5a3230e2122555c1510b9e50d436381370ffd235e025802b079e0f7493f88d7040e0de413f869d05a20bac67d85051a49235e1eb83dd072d1b1e370815100560e2437e83910d8e16346ad82b11ab20c1c1758d6524fe346a363c6e10056498a240ce0b1c620ac4240436983e6422a0a8c02b02a20da436388d71c26399415a829f056233a46ec8df90dfa1d9c18382eb1cbe39845558d2691af1b1c1b481511b5a1f6c70e82b5053e0ac467a8de509ae4dd40a18d7686d305446d387e302a20da4732447391ae391a1b4c7dd1ccd0996025836904220856aee81a682a304dc2348df504ca054472e8d4109c505461328df50dd204dc220802b0fde135c2398d3519da33cc35d8707127224dc8c991f32c7a)) (q (ReplayFast.packedGroup 6 0x4a9a37ec28315ba112422586710cda14c4321883e8adf0a0c56e80870462111c2b4856f2036364c6c886ed123e19b4321864122cd1bb644891491b9215dc977456f8ad20a0c56e8087088e18d436387010dda25e481286670892113441b882b15622b949eb87ad1f310a0e043938b0505155e2c9828d8f1e0594a6f4283935e021c1f982310042111c01780c51a26036444c897325de1e3c1418ad3106a3ce43638f408507111c22694e0810f0fcc1188021088e00bc2e78283010e26bc06c80c51a26224444c891f12e636cc9538add051a19fc33d86751a1e34048b3428d888e3ce468c84ff0dfa3cf2043c2830b9e1d2411882250066008422380870a9a0a3456985510c1e27b40d18dcd02e220d44478f8f1eb23e4a146c601010f0a0c2e78749044a2b74336891f112245246e48d1f25de4a9c01f80bf09fa030438f85050e461c8446083350aa2155c2aa8ad30c12261421e803300520084223802f13da4224545879b25ca253414680a71256021c41e42838b9e1d244c283f3044a10f401980290042111c0178ad70bee2b74336891f112245246e48d1f1a264bbc953803f017e13f406089af0e3e1414391872111820cd42b7877f02aa22dc5698911002e17cc4f6908915164b9414680a7010f021c1418ebc8e93112422586430e92212456b85f715ba20fe323883e9093190c224844b0c9620fe57287d58e7a14923a4c74915ba1d9e33f8dab0df91d2629883f30ce2247c4488d130a8a26ba37ec67f0ce619e46d691668df7111c80d46ed8ad218d42ef8701123e27b433786430c9251340e78a488dab541c95346c78ae215cca6f46c1888e409231ad1491122111c9778dc90f1e05942ba859715a518c622484470952125c8814385808e52821c0c385070118b60a0954c8b4b01d4949452d8aee391c1ab91948a570fe49af45219ff23a8c08d8f4c85ff0bfc81f9033092240a225ec4bd1f3e169c81744bd8b4a168c7d4448189023dd42b88f7e890315d42b9902080570a9c01543918c12165a17fc2ff206a125481342ff894e123c81541518c761a0a033c2a70546403a015c009055642e2004d0f90546435a002c0590002389499c4001800a363400091fd00121b5c02c82fe8013000403380090dae339c31186310b2a4caa004c001265a019c00094a523fa0d2401585690012133426584b50722337470b8e131c36383435c806302a2387437e82a11b8d0e46000800909961334a5283910dfa366415a829f19a90e460008009099647f48dd806780ce00146c64067800213248d7400580020014033819f89a246ba033c001294a019c37d85310a59019e1c8819f00ce1c0c00091bb23f910ce1f9916f254d0e460cf800500021b5c3118631087212f2132c3ad2375067e996800082a31df4934894f0f35019e00280010012134c6cc400580ce0004002819f02a20994b038cc505a639a2132c001294a392c72482d30de637cc14c8dce82a3067c002806702a2392c16982b31be505460a88001235e12dc290932c833f000400280670dae09ac6778ce305a609920a8c00500021b5c1358151033e338c132d6070d81067e0a880050002067c6628df3055e38320cfc39102a3001403380010dae09ac1698e4b1c32581c7a395f91cd1001629584690a6220240008447100e1b5c0a88067000252940cf8265000a37fc6fe82df0dda342c700907f2a024c5469d81f7086637e2002c001294a067c13284810dda0012240c06700020a646ee8ddf1bc20b7c1578d071b8e41fc98a8d3703ee3764219c4cf235d0996234853104ca33b20cfc703000247f40cf96ba80cf14c400094a50dae18d4315826b086614ac316806719da336436085250df21202360ccd919da3d1c24040678e3e0f841e7852b05ce14c403386c1000252948fe8059088e18d431583dd0c6209ac293874900e204d40598111014246ccb5c92e902c5019e03386c1800218ce25d91ae8c5b0004298862d294914ae2988001294a14ac316d60704c914ae0008531265a46bc31a862b0a5618b43028cdf09c918b6295800123fa14c499691af00b20f3c1ee86050a421394b368fc923cd14b637a95268a57000499691af23fa1b5c22388090c6a0f8c315862304d647e425b8521237510ce21980010a624cb429091af0a56529436b826b0a5a581c37680668a5b02142728f471ba914ae0048703086602142988001294a11dc272452180021b5c02c86230c62522225ecce70b2910ce04285310002002426784b729164cb20cfc08507c20f8c1eb85210566067a033c5312a4d00268d78000800b0a646ee4001800a000400496071c46019c27f8e4a80cf0004b03875d1c9d00260008d870012019c219448185363352033c26b090238c436882d31e8e019c6f74481800a14041358d9d05be1b441698f470c5910ce00480051cd238bc16f85011a290c16182852a8713085c05340678536372a004cd8109fe00160008d8d00ce1c7c0028009071239247178ced19ae38421c4d60719c613643a986c108663932004c0051b1a00040048e4907121fcc7274389800238343b682af1be50026b038d99000b00140048d8c826f01cc95540098002361c28a8da0800b3634002813707121b740338715090224dc2df8d770a5a12f40048ce08a5b494ca4144bd80ce0a846e5850505a2341a240c0670d6e) (q (ReplayFast.packedGroup 6 0x59f24a4c337271d18c63188cdd091e336c4f3813b19a921a64a4886901d933762238cdb0892405a66dc6310912128424d8449027640aa66bc44719ae122424a911499af112422391090942448a342c6570c7a1a1266ac449088e335488384a72205335624a848f2219239e2288ab88c63336c01080290c6212140528545090a00840148631014e335466b86a104fe1a9c1dc8cdd090e0004224844711ce43dc9098297214d337635080210d4e000401484471c5243b490982972141336e224902899af00840148631090a02942248447066a43442a28cda99ab112481480210052121431880a5088e335c66e8cd50286436c24590c899bb335c0108029090a18c405286a70896111c66e8485004200a431880a5088e4c1c0a1875f1e66432428290dc99bb336c09c87551da9336e86a84872191335e224844719ae336c3af875d2149336e223903f0916406a66bc44719b6335c81f4cdb99b61d4c01080290c621214053844719be121c1d98cdc99bf3f2c15183b321ed336e2238cd719b6279c18e87770fe633742438fcb054643da66ed081054643b24f3c485004200a44f3863099b70c7401484850c62111c3ba9111225e4c1c2828f3e99af122c153908099ab3354885848b224d335624884872221279e2a280a4921700cc0108447089a242c0d3471da57a15ea318c449088e18c44f38cd50ed21c7266ad591092e12b4251910693cf18c466b876919aa112422389e7091212547774cd78892111c38e490b8b2218fc0d046318c62242a66ac449088e587a664c449089a3e624f3cee909423bda485c449088e242c7768ef5090e3bea485c449088e242c249849f2209242e22484472216123488c48658892111c48544e38892111c3898611013e138a360c66d231a54b233ec449089a454a33bc08700ce4f5431e9235143d19d6329945285ff1d8c3b782e2810f112422382fe80cf1124223808700ce0bfe360867505fe21946c284870d0519d62248d870916121c09d8d9885ff279c360844b089a19dc17f86750cf618e217fc449199204ec17f46778896113433b867d0c71279e360844920622614244868320891b063608449088e360481290171afe123c4f3901a80cf021c24286a70d4211240148021088e335409d8e5519ae360480b9019203a126424a8e9d2036336c10b9007053e3f7c052921302863f1c0338ff299b700a401080a699b3111c10b82b1200d335e0438cd5027612140148cd7091a12242459035207e3a9466c900f19b602fc0a08d1f2536224444c8f7d123e25cc33892ef06ae1bb266dc08719ae122c66a813b206a413c79085050ec6411a66cc02900420e2266bc087090a112466a9027027640ac81884a51d3e12848148449005200843fa9009014a050c1588ff48277112409d90270ed240c209dccd7090a10f40148021091a122466c903d208a3aac37787eb20be4174361877d0ea61d7c05280a724b2416482a813b03ce3eac7aa80650b56004a66cccd709121fc43b4903299af111c8128769203133560438449088e261466387f11992405c247901a9993126c2439028998f11242238cc7202e124480e4cc7890e127481549858892111c8128487206118c63188449088e2612555c4a52ab926164c28ee9091e3baa4c2c49b09123bca318c4a30c6120fe41f8dc8921743d4878848b21fd1d9e4c288b08e93099c13488b48d8f0cac9724549939a51a45664087810e242c5558749198e1524579962f0d8e1bb4664876715e608c422480330042111c26f809f13fa068c0b88f909993331c3a485491216021c118876719923de4308950e99932bcc0b8861113f91d9e3a48549198e2bccb1786ed0a7e021a2a4c90b0a921a0e3b38d8b1b1a279c81e45499216021c6648549206633546638231006600840438cc90892111c2a484df013e068c555890b00521b1c4f9868324363de432881ed03ca3e8266accc7046200cc010808719921124223854909be027c0d184dd1556242c66b86c713e61a247bc81f90fe6402a664c087198e2aac4858231004200bc06c8cd519ae1b1c6644cd7a06619f48224cd5955633543638d931b22194c8b34cd5804208c4017808701b2331c4858cc9936e03142a38f1c998f021c6628605010d1d2655587491216021c33885cf198b14f40364cc38a7e2462126c0db04992aae043853d1555261606293548d83261436084470cee19f46c08d7f22cd2aae4858985888e4062485c08707e622dc424890b0b9e17ec30586110c0a2bfc4fe8af30aa226124f3c67b0cea459a48cc4490896198448c4985aad605c44a7c89311fe15ea485c8b70b9e155c485491981fe149a485c91f0bf6235a21bc3f5086d235e2b7866c916f14c4036477f8e26137237ec40708511bee1d384288ddb271c1408aa08c6b140c80f456f8c8e191432185310892112c3ea8b048aaf0fcc141c891229254d468f408785062b742ab89af0a6e0a0c56e8087089211342b7866f0c8619143238ad7251e2b922b7c087088e247c44891490c6a372497781650f1e165c56986ed0df5155e1418add010e111c226856f15a61bf431a889d123e1dfc3378531116e155c2c848b788921a2c969873d01b603fc572945f1491212628084ff0da920fe8be92a68eff19243238a492d122b9237ec087088e406c37e8749923e22448a48d1f0a0a) (ReplayFast.packedGroup 6 0x28c41fc8033004234344bb83331a2a4e4443280d52d22069c11f4865938e019c51883f9045200a401089fd0142022c74c8ccf051e0c8474b886514f1345635080211a1a09fc0338a310052345c716969113fa34544e34d1795421a843578af30f561e647ea4d158142022c74a4d0d86921bb4683c337227d3366304856e95bf114480c49e789023dea432c2bb070118de014802119b218dc51888651a1a029a432ccd90c6e28c44f389fd02de2a843d38165088e336431b8a3113ce165c56f8d0710ca11242238499094a405a683c6371462059466c89e7088e165c56f84491d3e3a7424588658c0a2b7231bcd0719b227f4432863f15e605cc3768adf0e061124223853f0c6e1382683c8650c7e336456e86310c2627f457981730dda187422494110a8a514c9698b0b12321ca406d936f14b1219666c89fd02ca341c0b29319158e2b7c3818cd913fa111c2268d0f0b32181468a87ef0fce2b7455083a310c92b7e68b802919b22b7c01080a09a2f2b7c66c80290042029c68b8a311a1b33644f386051a19345e56f8d170c6f059466c89fd15e605cc55083fd089200a42259303047e187431686369a2f00840148adf19b2029c0b286051a1d3456223844d0c7e41ea683caf302e6341a56fccd913fa0594223844d15be271c0458d151462345c0b98af31a1e18fc2cc87eb1d49345e56f86ec9a2b33644fe816f0dd92b7e224844715be18c456e854b09bd343e223844d2cf9343666c89fd02ca111c4f3816f0b2e1e9c5504adf99b227f40b28d0d0fd61fdc56f8d0f01222b743028af313ce05cc5188aa107fa4f0256fccd913fa059456f4d0f8fee1fac22484471dca3b6c2bb8af30c0a2b74a0f85451dbd34367528cd913fa07d40488add0c0a2bcc0b98aa1075a403a56fd53b074a2b1c56f8aa09a0f4c0c5504adf87ea2b7a681c421287533c619e841b1b69336668384350bfe18443048aff15ba2bcc678820d1a06331c66c85771a161f9c09d4cd9888e407480c8cd902863fca681c449088e1fac3ef8d0b0aee3e7480b85ab204533c621a860915e6184456e8d0d0892111c67886a70d4200a40108d0f0aee340c3f591a71caa484c9204d0f8892111c80b90071d3a12641578493203a3fcc3b690189a1b343421a4d038892111c7538d032059341e21a8d071a1b34341a4820f0d42008422385ff0c2218243f78aff15ba2bcc685827f0aee0d647e34d0d87722a82683c4350052008430880a51a0d342e22484471f4e4084816848b0b56412c3ef905a9a0f10d42ff8aff0c122bcc2a8861115ba271c9c88ac70b9e059435086af088e08640d681cd14b2101432686ed0502093c44f88530b5e1eac3cc8ea71a0712348104cfd8c2210d267dc3ed277521be1f8886f279133a604f8222998b45b48af4adf867a0ea41bc4a8b88264fba531c7130ef504ee22490310276122c8274a3fa31e19c24f3caf302e227f24d1c40b21c922de6d68dab22cd1c0675582931fdd10d62b78cef13460d249e886a70d4200a401086af088e11341dd870104fe10d40338a3123ea2bcc3d5879920223f54151829120023fac19391c4886b0eec45b8415105e0fdc21a48b78e02268c1f889e71456191c45b866f123e4524407878f285128ae0338a3693cf268c35083490e021abc226844723ea1eaca14470193460d249e886310d4211243578add13ce38b456987ab0f32410456f870093cf18c467449a38c62331467486310ade33145588a8b13270fd41dd818f27e220dc9f4938d07a255a2360d1bf2acd15be2b789930c622a2c9e88aa10d820fb422484470e26138c26e89a30a620c94a3493e3213e298c5548d9f147d264e4c98a2b07da019c36083a1085234442038a0929aa28da4c9d3d10c62111c2268add00ce33f450f89e713262b4c54cc91f22924f22515c56f0d821a843578447089a47d43d5844d088e47d41f683a1085a34441928a2b09c62662515c3a107da10a420383b329aa40443cc8af88d8315bc9e88631088e113446491490d8228ac56e8aa123ea4f245794a2b8d82233c46288c9229215bc67e844d2a5a1e3c924877f0c8a2bac9e48a988eff19b467d866e8d83233c4628cfd00ce4f443188449088e287c5188a2b0c8a1dfc337456f99fa019c9e884470ade28c451586450d8223244679149118a54b4336878f0ba24dc45124cfb916e1c023bfc5310efd15be67e83b9089a36f467d8d070f1e36e40c784471a06342c322856f15d612043384d039a0624a2685c66d0cde14dca3d4cfb86924f443188add19f61bb2683d52d12e6340e46886c093272b5c3808db28d830ee4033833d1a0626cc3608d07064a138c4c94d07867a108c11483fd031e46041ba96630f1e00046dc91632d5237a4192899e8d830ee467e806727a218c42268add143e191c6de91810e021e3c3604d03867a019c31886a70d4200a40108d03143e2b9411483fd031e2014680921306e9340e271854987da108c0338549146e264ca6a83252c1e28222a4c33d0d4e1a84014802104520ff40c783750002484c8b18d010a9229f2680c41b250d33f62248ade99f7027ca484cf98a6e19ba67ac1ad226133269eb87ad199133ce32393d6846714142bb823299df18c46628ab099d3019c50f4ce3854e0a3c8574cdf80ce28c266ec4132679336e0338a1899ab104490149e78322)))) (q (q (ReplayFast.packedGroup 6 0x3ca448f4d2b8576504a585c3e91615330e69a89e5159a291466b8ac096170e8c2144aa1883a4d62509d42f24720be4872413b942618c409d87f10a8a2c2a509ca131a6a2a845588cc31a6a00ac5668a45081a27940198449089614fca3385291582036c2ec9458954324645508a490066112422585451a1e149406d865915ae50ba550c03308922a8429f868a954338fc22480330a7e14a406d8aa11a5650ba3bfc66d0b9e1dfa48cc5451231261638987748ceb14c433a413b930a04ea6a5c0330892112c29892c49a930fac37e4d4181b635021d4c40f0751351e208832722fd351606d8d0f806611246874d41ad62553a69fc413216134f606a82e09a6b0fdc9f64d2d8a96297a68cc64719f1345601984490896198429e85249a1f151429449ed8b9e18c44f643a987524c3a66cc3f92701335e2068d708e031c047ec43bd856a0aac75b4291a4b60a4415182a7051e426a148c3bd052255ea667c837160b1c4c4004ad38522404a554c7f120bd29f63238645160929a6080831694bf1c4c3bc4a53906e1dda51cc3e11a31147e24884ab1dd104367e5851f0219289641a8686806700cc509c6770add28262a8817326ad2776152828f054e3b0a46bd3f5103a192c5294519a0c641cc14c8eb0877b424c14a90bc806700cc28c88d7077900ce019890b8826242a019c9dd11ae14640198729141240f46c58d8d07f21d443ac90351fee473c200840d081610c451c829b05760e047f0406d8b9e18c403689ed95a6177c4f649f3906e14aa4eec03312321d0446b85190c8e1ca4aa493f521e62072473c8e71561267e1d7917891af00cc46b8919133e1d0428c864700661ca4224853314924dcc9fa90e512fa173c4518251049e036c0d69533086a2b5a4cfc51900661ca43a0899f1a6a28e24cfc51900661ca42068d2c91af1464019872911ae14dc3a08d35133d242e41b90b091af14dcb7248178bf601b23a9c1a7048d1666a3b8f0a8a3300ac28c8acd106e1d4c01580330b3214dc4e68741123229f452f84090e26246452f84490896111c26e84e10b9e027c5019459285a036c0d985270cb22c123a9c03300562b94299903d0ea22c2a28cc0330a321d443ac875300561d0418f8a7c8ea700ac7fb8537139a1124223875309ba13842e7809f14060e9c21688cf118a17ec46b475396162b9228cc02b0066111c28c85990a6e14cc4e68ae50e8229f418f87530e9a1d5487484ff21991d4e2248447199e137404f85cf140619b4357c3a7266d1666019903c8a3300ac019864914be24644e68537207900ce01585310eae00cc29e813b15c900ce0198531077b1ca49338a69239d00ce01987570eb64df2019c75b0eae14c401983bd02764e3467e8ab0889b2aa49e48af8877b00cc3ab802b0d421abc22383bd155233f466c8ae50f562be42288799222d0ef6298872924cd00ce298802b0e5200cc1de853100561ca41f6926714562aa41d1844d0852100c3a08a7c889b23244679149118a54b49e486710f1e2be42e78cde877b280c3238407077a2072019c75b0eae00ccb4289e4877b27741f8844712f225f48a488c52792203c33489f30f1e173c485859680671d4c3ab80330b9e335c3a987570a6200ac39483bd0a7a2b921dec647239e19bc1de891d123e25d48a48817101e1eb4b2f403380ce00cc5098599150500ce3ad8757005600cc0108a25089a068431f8519116d16663ad875707f25892226c44d2d0a2862226c531088e113431f8d0f0b3217c43c7931928820fc49bf880e944b1d6c3ab853100561ca4350803300421abc3d581a71a7a289455c85eb1a2934f60b987991f2d34ee51f90889a6f036c9b74d35881634b68728d2b8b9e01b2534c40b0e8229a2693c50109fe3c8a692c4030855346e80c91e9206d346600082e29a2f027c0a64d1595f23b5c5274d0d8c8e192452f4d0b80020f841e7832705c5282632391cf0cde0ef4206891f133251545044cdf8c7e574a667c449088e14fc27044df8142137a663cf0b228e344256bcad713d92c2e6638449088e4064813848b20692bfe8a3890c95af176456b4af387d6427a56ec3ed213d235e46b8670958f13e449d413b888e04ec8124889882a2222550c067141129e624c8eea911320bc9f4402b9056197c015402faad605c4444402ba80e1124014844b005e00aa3ead1d7085100ae39e852f0faa348c0884009805600223eac5450fa92966204940c8fab1124225865f0fa928c6204966893fb000490949c78f4e18249b8486581aa0cd417246ed832218246874637abca4e9c2be456f94621bb42b78a31138e27f40458029004202844328ac7064a1bb41d083ed0c6e296421288cb111608142e7863115ba1c4ca374a3190ca2b1c1f68a5915422bcc57f8a3113fa2c2c44588cb085128c60338a3115422bcc2b78a78961718dc224844716162b742a5871309c253cc26e4b0b8bc202441024aff80ce28c45508af310ca2b1c1d0953b14f333f453c8adc9543337c010863f10ca2b1c66c953b14b20fb43508447089a10a446491492a5a20443c7871f0b320cd406a819d2ca529e65508637088e063c2288f7494b3100c203840514f22c2c6cf8a5886bb0d744b983c128c525de3cc8f7e8adf0d244328ac70c6e1a84357856f19fa33642ff8add15e61eac57f87991efe0824685486580ce) (q (ReplayFast.packedGroup 6 0x44d411c415782ae22cc43e81be95af182c38987f890f31f1c43c4acd92ce25c48a2889704a225966e489651a3d2b062a886450b5d0f761ee83cf00020dd43d54ab98c92468433540218042453a558c02128f12a8601092ce9523008475c474b80421d2a541c0212a1129f601096b294e30084a594a6d80425342527c0212bb5292601095ac948b00848304a3780424ba2414c021105128ae010965c943f0084a984a1980425112501c021272927b6010934293cb00848f049cd80424ae24dfc021245d26de01094b48bcb00842f249af804252e248bc021122d26ae0108cfe933300849cc498d804237da4c3c0211a4126060108d04928f0084a3a491980424f6239ac0210e6923c6010934483bf00840ef48e78042467246bc021233d1ede01087b6916f00849e24845804235e2420c0211eb5205e0108f568eff008490b46ed8042482a359c0210d6500d601080348d5f013425d84628d4f0eb48dc46a180aa4a02341c589041223c202dc64700b519f62a893568c1b013423043058cfa0c1430682ab1af519f66cc8dad0ed636b46cc83cf00020f843ae82e28cef3034645962f196118ae5ed8c2b0b8358bc61e43058b8218ac6bb8dad0ede170418280011ae60a546b746318272474a2e0c5c11b310c163188dad060a1d646bb43058c6235dca938305290519d600083e1079e0b849428a388c6317046cc862b854e18360008d6e8b831fcc6d645ab8282535a2b7ccf70b8214a22a4c40507d608e44488f0d2a15142e1d18cc6846b05c411a44e3a8d2451ca43422f8042105c15d833d22c6539411783cd2ba200d4aac960888e311f4960444d87b20f2c1ba444b8042034494444499f363a6c0f48f72887b0084694803501960682033d6dd00cd10d601086d128e9021e0108471128d01b600e925080cf328c65385d5177900ae7fd802b1d4a0a647f2402b85660a6c74b402180560082019c3ab25ed008621e8033123a008433b856f089634340368067143e1bb43378d4b0efd00ce0368cfd00da021c33b856f086a451401984070896343412880db00420ecc68789af290e29b4223c32b2be910f667e806c80670084225806d19fa2922014c20b1001008603686310c120084014844b149e19dc2b784470a6611442a290188053008404386770ade10d4014891d0896101c8a28d0d089900a603686310c1217fc33b856f089634343bf40218c62173c33b856f010e112c0198449004214c429c89990a52036ca174021889600844cc84350cee15bc04386310b9e3562010c6770ade021c21a86310b9e19c448e8975228a01b430485ff080e112c686822704a244c4271948701ba10f40d680870cee15bc21a8cf30f5a01b431886090bfe1214224802900422bac53885ab07664bdc0528a91011e0e8476e443d80ca10d433b856f010e112c03686310bfe101c2e78671123a25d446b8cf30dca247c47e88ed1a1a10f42a4898708a2142c47a85070a12056438a80c30e5e250c422450b8dca186438b857b0af21cbc0a9877d128249dc42086bf007e142a2a4c4350cee15bc04386310b9e19c448e897519e6248c4748449088e16ac2289109220612c43f8876f02363a12271c6310b9e19dc2b78087086a19c448e8407228a112c686825122620194113897511ae33cc372892311d2247c47e843d130226dc4df85510f5e06d42d5893b0e2e02c422884af096215ec2bc86b900724f6a226cd4504a110d60368cfd086a2b9431885cf0cee15bc03686091aaa247c8a48a2b1b72113221ac06d15ca18c42e786770ade021c30483b31aaa24a4468891f2292152422642ff8a625aba16ac2bb1541021e043806d09c634d40158acd00da0b54522840d156218c4307856f0c1217fc56085cf0892111c6a8942d0b56239c80b42d59232021a09dc0fd287d021e69a808700562b32043cd3500da021c56085ff0869021e69a813b05fe2ae42258a45081a021c2b7822900da1a9c3508449005200842e8942d1aa20ecc0d685ab0f5a0e646c390292062484c3f882d52481112eabf806c85ff1bb4036408780da34d49e8860d010e2ac2036c06d0ade4f44341806d0ade00cc33a413b9a6a336a036c06705fe173c318844b00da287c0158a370e2618aa036c2ff0b9e04ec66f806c8c57112422384df09b901b617f802b15f227b422585cf00da1c4c26fc53127c504ee3c7802b08960bfc2e7952d12ce25c44ba88c50276190c33e8a7c8277112c17f85cf0c6204ec22480290042111c33785310c56137c56b462b8a6200ac3188cc9102e2b92225c2ff0b9e019c69a89e5143217642ef802b15822ae4566959719be191c541878f07e2203c4b38971228a2314225866e85ff019c332813b1a6a00a401084470d5e279450c89ab0056355448e891f228a452417f863f19de2ae49e48a830c5617ec0518ab111ce02340078ef08c57330c68a8612889700cc224844b0a62263429242ff9a6a1abc0158d55123a45140338a190452273466195c91a6a1abc0338a190c560bfc45b49cd9a6a019c50c82290cb2459c6d682ff8452459c1f080010066112422583ff05fe14924c6c6590cc2330a357c98d027600ac4e68a03064a1abc6aa498d8276101c6ac898d1abf0fb46aecdbf1ab724a446886fa9ab30c94b6c4d5580661124225866d0ce2190c298852495f3280c2ef8af89a9f) (ReplayFast.packedGroup 6 0x22646888dc913a605bc51d411184e209ac95040eb88460dfc3f183c70222183c07541118e66273c013802d14421f5c088882d1bc11f8e399882d2a351f5e39984230fae0dfa075cda1003e00c4138826b0c021fbc07547d7a80220b432a801f006209c4135935b2716068c3eb8825078e0df43f783748faf1f8c3eb837a9443282c3994a0f8aa218da399c36d0e660e7c211837f051b0fec138826b06ee0a341ba473386da2884135842306fe1ccc1dc860f201a108c1bf826b141e2c0457a85d3246a2b82510c42306fe0eb450dc3fb1b41283e20383eb1c024e246624a0b9062348a4e7c655281d0db62be89cf1be60db45168a0b1466283c2e785e30bbe176450d8a21144e385e2ad8e118f9a4932507c40707da09bc1358dbf2db2016c494831d0e3e234489e8b0b141d38363d6924c941720ac5058d231409282e4158a2d139e10146bb92ed144d0db6211837f04de09ac7068a051c2228cc1b68a0b1bb6598438f833522790db6136832f06da384e463914512ea37f21b6c3ed04da34441cf841706d938461368d009c1b20d435686a90d461ac432b923526b6286c5509493144137ce2be8df30afa38344e7801f004e1fdc3898a1b0146024475193d10bc628b2706c26d003e009c1358e0d0e26028c3604e0d803e009c0508ffe9c1719246c04e058e9e0b922bec3ed084609b413883b31a6628142028e050afa28b2702c26d0766371451382711a662814326840507da09ac7028a210e66283c70581ad1c19382e1368271072648b41e3841b1416382c5198ddb0e3e5982706c40507423602705c26d04e20e4c1cc841b0f5a28cc89d831d1b45382620283ed04da09c48ec866d285a0c7448f81ad22920e4cb3083c70e3e368a702c64d04da09c413585d10cda50b448f81ad22920e4c40793c9078e1e3c1bb8a0e8afb09b41d98dc5144e09c46998a050c9a09ac1bf83fb1a021ccc1ba8377146628840b2878f0aa2203c4b3896d228a25d447f8dd70afa169c1274e038bea1a221e0cdcf0782533a700d58508512a1e1158a869bff0fac9d4956c9bfb517cadc93f48e7f1cfc18a4df98ca217b43404df785fa0be484a497784da09bc20e89769bbf191c40e4dcb8e3e49f26e3c5df0cd92a1e402842122e90cc6543833113dd2a1e6e38a87151934264ba88bd05e62072567c6491a1127a639487768acf1fcc136856693431c4c8f8498985363aca4bbc0fd06251a16793906688cb09bc13883f71b465bb41f2433193b205e44e740ab86fe20e46fc837f01560fdc00f826f04d600b4199955681570dfc41c93d304da007c013826b066202ac91a938b014e1fdc6f6437fa7a611941bf89a7279a278453f86a3003e00c435887ab034e25dc55a437fa7a6007c01886850c7a37dc4d086850c7a0fb423293d30c024f9c567898913920dfc1d18d110a16231c4f489ba959f1a1431e93ca93d31944b4149a18d0a11949d289a08d0b4f4c351801f00621ac40d086850f56372c4f48a0f151a05c441a8f8293d327a40b98a8782de28824f4cf7f0f32377c4c7c82d11651a1623293d30c7618049f393cd134226244c78cff13910dfe31e801f00624f4c1bf86011bed0dfe31e837f132a15de41a868488cb48d4351801f27a64f4430084650062069c35887ab0226009c051883504d627a42bb808d247a27622bbc26b1d3a3a2491d8ea70aee2a324f4c01f0062069c35186b10f5627a45438acf12ef05cc4bb4df98ca618f49e9801f00624d6c6fbc1a71beb0ffc2174dcba7a6372c4f74df3803e009c050826d04d637b26f7c60f246537b688995a91fca0a4c7e74deb84da09ac7ec8fef052a0a3c827876d2009379e44891492bd6593a6f2c26d04e24b62001c003043d378e8a4889107e257acaf3907c9bc31cf40bf4a5f8a8e297a6efca2119fe2bd26eec405080e296a6ecc26d04e210640f087cd073937562038dcf9b7a4f226e5c9d92c5e273a6e3c17102e6283a677c64d036633ba6e2c1d5252d370e326826d04e254441274dbd92e623445854db58cb658826d0c01f006209c4135837706ea1e9c0d14d9984da09c43e68394960f296c8988b069b27364c6cc4d9d8ed63fba6ccc26d04d63f147ee828f1fe1364e136826b1f863f6a6c8c319128e0c4a438c13110e219ba6c6c28116d5361e18c95b3136d3616011801901b108061008dc89b0337b412749c7938e46bc3994d7f867a0eac1bc4619818a120a11ac171046a114444a889311de23fc28486190af535e62028323299634226bbc1b30bb250b26b9c729239d249e07f89269adf1ca42944d698a6e427a6b3d5330a5206b4394950c9acb114429a910e95bf14d456f4d6390e204c26aac6611a974534aaa898c9a8b174432291f69a53158c0ec85c69a4317646d945158ca617242e385150c3e1a0268ac3ed276a10aa428c64710a24f2221ac2bb0869343e15d8d2b065210d61899173086a0b82083c2bb019e041c9f94d0d87720872434c8690e5d33161f58cc51a9134168a2913099ff101c67ec3e92c5933be20295a5049d337e1d38cc699b722448a48dc922ca203a664c4071aa118de0bc86368e8f1d1c3a186b28133027404c803499874b9c9264af98f9a0754aaf44578082115a010c0b3009e0082575d14d15cb0f1c12248b38f8e37122c1c7890b061eaa43ed03b1ea6047475441298252))) (q (ReplayFast.packedGroup 6 0xc53a428d88060db41f582250e3e09b413592a70866259c4b8839f112e0a346e4826106960d4c45e82ef05e641c43a7906c8a330c7c192899c88cb0e7ca3140d98e3e00b406c80bf0daa285406a89a70642299a100c321134d036638f826f04d60c7417083c707fe0fec50a8a7f2c964a9c48f8971112e42244f08519134e500456180d901d72ab4299866f0c92355c52040d984da09ac4d0402d863a03ac016846501b209b400f826f04d60c741008da305ca0f1c1ff9219062508064d3826d04de09ac18e871f04022b2428c82e12baa15f44b3914512ea37f48d28a408afb09c41358811101a0fc43c7949f14fd14661f383ff102258ac50a446584da351c2328a051a1500b6075826d04de09ac18e802d01b2351c23283f719aa342c170874f15190366135826f15c225dc50a8a4104da09acb258979113a37f41008ac8805b03ac00f826b005a0c7428c82310afa27844c4889912e64a9c38f80d905c92626137826b1a3e422405f916b14fd15f6136801f04de09ac1fb8cd524320b8228cc26d0a321d046a3451981d60c744f089a7142a0ffc6d1851904da007c013808b014215f414789dd0fe63b1a2bec26d04d63adc756875d131114662be801f004e0c7405085188afb09b400f802704d60a5c15182af01423ab2075c26d063a03ac5198a5506da0ffc6d1871f040259844b3914512ea0e9c4ff8dfd0afa274a52aca33073e08c4146842307420982519ca33063a29541e384011b461c7c2194a5584da09bc18e93ac94671aa4351826d04de1ac4138831d06da08a41ff8da3082e0c542f28a058e9e36b22bec26f234903ae137831d064a03ac10089c907da2b348d2899481d709bc135831d15c203ac1f5857c81d70c74135826f15c225dc5198a05040203ac6ee8a5b2c9629544bc88c90c8e4f5c21487ad073e3792519c31d04d609bc57093c7159a09ac18e8aa514663444573d64b11912b861ff8d3c954b09b4135829705460e846d88daf22c62a92566c26d04d60c745668ae1078e0e7c14b82a31b460a443ae907095c3384c6884acd84da09bc18a83130e5234da54ad45f05f24fd2546c26d1fde09ac7ec813505263aaa525c26d1fde09ac7ec828f20091466136826b0a320a3c1528eba947745c47f6411987d610143248af308560464a64420184da09bc100446588220c9c2324a21880e592250dc3ef1a2527de23a8cc293b31604904498387d610ac464889104711cfe136826b1fd23f4c14a90488d83082c10b85c68d5f0ecca81441f84da09ac6f687f30d8109861308a7e8403107c39f41a9874a3332001c36d04c209b400f803104d6000c0f3816f293a06847b7828f1ee1000e100826103520db41f5826b00061abc6ee89d91bce23244c149d99bba17c42ad83eb003e00c41cf83b3085238040d089d313fe231c3c7914b0c3a381a357cdb5083606b40ea8d9913a60e7c2028e0a80070804136827100061f1c20d967107660e52001c20106da09840d4837f07d6377435789ff0c120ecc4168a5b01e237741f5826b118e23244679145112245244628b0704a244ccaf3866f035a036c0b2853100051abe130836d04023774b1483eb04da09bc138826b19e61eb44c188c91122347c05f86af07660e546f183c729b5260e1f5882d874210a2100c26106da0fac51084191bb2526435782010f5a20b44ff84072c5233ca416ccff21122c04399c891123e3482100c26d04e20e541ce839f035a35244ff8b0102de176410046af9192233c4489149118a422468f8a1b13ed0cc64158d3884c306a42b4837f06da09b4138826b153a1abc48e891f125245144ba889122922344899952d02ca1e3c4168a950c8a09844ec8f0b147610643998aa50f8e0e541cf83312c951cce136827127ae35243d6839f07290986322898304c2079c5108a3b080a09448988065036a2592357c56914961abc3c794df0e6654b2525c26d003e00c40b281a122660ecc510888f1b8a28ec8a28975152a10148988dc31b66169c20d8dd715491abe1f582250d5e08e44478899228a25cc41692a7152a19146d98d210cde27645108a3b226213d42d088f48d5f0fac357888f113245144b98a4b105b37642ad85f122961f3451d861d19ea171a357c56907d644cc39986af254d1cce4c1826d04c2259c8a2873303ce0ecc5108dc514762a54202864904a244c403281b515991cce4b3914512e627646908a951bb228ec39981eb22611abe35789d91a422a546ec882c8d5f0ecc3578a4b94362a52513c5d71b65286e32289efaa6a19ba357d6150c3a1abc416ca3b0a065ab2357c6a3039e17cc10f85970d5e4e5a198c31d085906a635186b10f560db44168031003e06a44f78a8d14360cc44ec91331e0a224454a891f1b8e19246ec8a3a9437286c5108a3a94370fac136826b080a192479d842908560e7c14b82a320de3e142ba8e0893df00c400f81a92c5e286c4f74a2184da09c41d98d3293df0cc44f7913319fa2244202891f149634846ec8ae694370ecc1d08a1b1ee60e841358fc507420d64147915d2a59286e136826b20c63e2484e482d8d461ac43d58031003e06a41bf836d04da09ac54e8aef0f3205e47c38f8b1f2e0e8414a8f8d0fe63e521bfc42306fe20b40758a1a905b108c1d6837e8fc74fe434040eb81d617e49e847d790924092399c3eb11a2) (q (ReplayFast.packedGroup 6 0x1402b8da5056a0ab480983011fad0a666d28a8b033f0ab47eb4039800a00e480980591fae0ab414a8ea90b4a3fb202cc6d719cd00e60028057056a0aac14f8ea91fae3fb466186d72646065c13f400580724134002900305320164809819f056a0aac14f8ea91fae3fb4026858719861b5c991827f059e4e1a0cfc05920260a6401c904d09a234f202cc005200636946d3819f1fda0dac7eb80590dae0b3c98544cb858a0e021b5c19f1fda0a641b58ea900720ab4826436b809a134410b92c8833f00e48269171053200e482682a1033e3aa214cc039209a369414c8ea906d640bc2658fd715160a847f644cb8072413414c82ad1d510dae14c8ea9007241341b582b520250dae01c904d0dc23e0482182991d5212b400290031b4a0ab47eb8059264a416c2ba908f05423ea47f6807f06010a6682182991fae132c8178039209a1b8426986bd0556404c9318039209a1b840268005200616347d492e3210a133409c903b06d63d4a265c2991fae00e482680052006013425d84cb0c660aac809463380ee029409c80a7052a3fb418395231296163c36044d3809a00148018039209a121424a84a7205e40ec265c07729cd0a66002900305a6414c1688f250a06134a002c039209a24d47eb8059099600147a9807105321344143c2b1050d0a6649a8fd7265a00e482684cb0532133481d8633205e410c24a86e1126a3f5c36b805913fa10e482d86b90e0e24dc8f98f151f520e1c36f4299926a0a624fed1bb04fd18ce26589350c663f5a265c4cb1d5124d601c82a72099001601c904d000a1b9e1538fd6800b1b5c02c8039209a36942658ea919e201d400289fd205e1be40349057235e121495d893511c23c944a182df0dce414a678c039209a1b7e14d8fec89a740ec26691ae899700e4159904c8073048c8018039205e334c7548db109a500e60919003007240ec2658e21235e3aa4269c2a51fad0a668d78fd68073134c01c85310dbd048e3b5905e80c3006404290431ea60b4479281152612172425e8b1b0eda051a01ccf81024601e4038807d00f63ea4754902f1fda07a401c8d991fae0a648018aa9208633c424b8061240a4842091c12314b72aa482144d38ea2417a143c3892025048e6d28da31fae36c48178a5b1fda3e042698ea9007207dc24b8da120060a1c030c2d11e4a018404981230eda40ea6d8c059261136866d18fd709a63aa46d28a5b05323fb2269cda514b63fb402c84d31b42029c4e9900307720a5c8094daf8f4e1ff26d1cd991fda368c94190031b5e0a9483a8ea89b5f4a0c80184d3054a3aa26d1c10125a1351e6a390129b330a3c8018d991b4301c409c8f5c9b330a4c7544d478fee410a3f5c7eb20b534f615a8ea88b7f404c1558fd705a6414c2df84d109ae408c69bc4ff207516fe1558fd705a6414c2b984cd05a240ec2818f248ae7410c3818485204616fc81784dd0dc2050c6948fed060e415c2b9901305563f5c1699053242a24e449b919323e6234c2c68f81026e3ea22b9c6e10ae601247c088d311aa47cc2c68d33870e3ea22b9cfc9210a079c1088fa9211615cc7c04d2b80ea012c1804d29852a343e7eb82d320a614141688f248b7f1214260903b0b7e3fb414a8d0b9fae0b4c27f90528b7f01dc35d83072906415c17686dd0a021c1c7928939126e24948c985bf11a61cbc7c087150422414c80982df19eb0aac7eb4cf180f201f425e4cd58f820d141cb4ccd865645ca572c25904ae18745724cc380964b22583c22d116e0f32580c647080e0e9cadb47338e66422257ac4070c8e58ea004c0091f952b8619489af1012105c69582bb0626201c39386ec95af105c1e48343068a22dc6874acd81b606b4a9949e79d6a4cb44f34ac98b422302560c7cd24bd2aae415860929d60ecc3e387310e6e293c3fe4aa587d6231c4649145112244c40f6915e9333105c4cc4a5f906a297a550c83515ad0f7640383dc95231744560450b87d2142a545c00126711a8600086a087eb0fd45454a8d84564aca53fc49d1555299e1e890de94b7000498b4a5580024c3251cc001250128ce31d8df894330ecc6e24137809204da502c65d1a51280e26d92cc93ff0eb4678436b89220daa177c3d305dd277600092c293a71b2cafb49af879e28e24d5c0472add26861f795e6933356cc50c49898cb2280a4bbd1b1272520a61fe8a908e9727b43a547d5883620a22bec3ad13310c0600083008a330e7cb6943e7a7425b8a1aac3b92cd90bbe1f089ae851b20ac4d54261868a1e32100d5f5118d04364638b0a81d7105441791de81b31f54336402d805a0c74055c3f7270100b6016826f04d60c7406c8da305ca44f41f383ff051a299c10080ab0812102c5209499159102ae18e826b05ca02fc6d183ff142a347c44c897304de44f413080ab15864bbc3c7962f156a592c48f8979078e0bbc30480eb04da09ac18e854b013e1c4c3ba877b021a3b04394882b0cce207456442ef81562b0c35686a90d4609b400f80310d6209ac4f081a11a422af42ad85f10b2e2a842a587130ef60a443ee924c851b098405f836d051a100c2418225017e09b41358d1f111e22644b992ef069a0d5445e82ef1f810a361bf857c81b300b406c831d0e3e09bc135851915c20db41bf828d14ea1b5405f82e107f6000a146c26f063a09ac570828c8afb) (ReplayFast.packedGroup 6 0x18e9ba8005204604fc0a1805f80d23c9202cc03d1fda01d401c904d00b2400c02f8061854e0a1c0258fd680bf0164801904300be00f47f6894b0b3a548c03a826d000a408c01c904d0d7636946d39483082e029c05281d524be00cc0808fa90b8e3d4c0328563126600d47c087b70ac9017e01c904d00961b9a02cc03d1fda252c2ce86ff2a4601d41368005204600e482686bb027e0baca418f530aca010482180451f0201640258fd70556404c1c38fa900ca24ca02cc07504da4b2401a81d506864ff2022c0490b3600d40ae85c6808304fca41856506060bb437f82eb1ea6252c03a826d0072413496685bb1f023ea40a980650082404c2dc8343006a012c67a4041827e3c9405780052046010421f8da51a5649947eb811304c63eba021c5051e4900f601c904d0536400c0028d29204500e601c8fed00863f5c01e8ad28087017c82187f700863aa402f904326023ea40308f8102a60014811804500b2404c0f5852d0fd501860218ea900be410c9808039262a0e6202fc0431d520174817826b00b200e47f680052046173c0308f81262a4ccc02f905b0b3a17243618571242201cc0ad813711be22dc8c980ec80c302b402c800520460184809905b0d8646242ce806280c3010c754805d205e016401c8fed000a408c21c806081db115c792406380863aa401c8fed00ba40bc02c80052046017c7c080ad00c311cc82d405fa02600e47f680431d52017481786eb13a60fec02c80052046369c999905b0ae20da47d48e4325d60c3202ec9d30d9609ac97986f11c1e1d2a02cc0431d52001481184851552410c24d8489207640bc02c8fd70a8a55ca02cc00520462aa4821849b207600e47f6828f033d010e0e181fb0073018475480591fae017c02c8fd70246018475480391f020e1c07a87f70fda3ea446c904320b6054c43b804280b301640308ea91b4a0174801812102363c947a9805100f628e202ec05900c23aa494182d11ea60454792405980b21db402e405f8552404a02ec12300c23aa4002902300723e04022900300be3d4c02e806311b6218404982af0946351a031d00300c23aa407a82af2025017e02c812300c23aa4002902300723e040228517205e1234031809310ba464c72380ec80b30184754903b00be0164809836b000a408c0308ea92076017c02c90130552342a02fd03b1d52049c43e9283200501660308ea9070e3ea402f80052046127c09180391f020114049885d2326391c02c412380c23aa401c8f8103ea07a4699901280d3140481d406180c23c94002902300d240ec3af850520a501a600285012045018600290231b4a27747eb86c500ea470420b80391f02011c034806125060c441848135130e3d844ac80a1205e121426d81c720863ea4035812280d3136498340619ea6011c03a803920760184034902f25e6131c05383b3253101a67d48065000a408c6d289dd1fae1b1403a80391f0211a424381232086136c1c48069014d048e25e893280d336944ee8fd700723e04809821d02461faa030c047000a408c6d289dd1fae1b1403a80391f020e1c8099341205e121c030820d208601a47374061924a0182091c0052046121c723806991aa0a8c8f9900324fe0c1c82b403984da00146d28da70072167403481231d52280c03a804925e6410c8e08417097a056c10381371c860e3401a8841229a0b04313861d0c520f9405e823b087a0dc48f1412380d240ec002902302463f5c27f850120a60b7c79241c3807a404a034c0390de6070c754821109aa12fc03490428423296c0e18ea9007216744a586f300d312f41c380692979070e01c859d1406136497990430b3612f207ac00520461fdc3f690431ca2416a02cc7ed20b500e601c803d8fe6417a01cc6f3202600e475480f51ea6070c81d887d00b20014811849f00ba00f4a4194bd205e3ea40f7929c838700e47549013055e067e3b6900281eb00e4754901300b24b42076d05b015b1f9482f4069a02601666d28da705520abc7eb900300aa57fc181836322c100e613680750092470417680390b36056c09b8485098e00d408980f5205e02b47a98069251a11ba01cc07523820bb420b8da513ba3f5c50190430092404c1368fa9072e07cc1a18035015a00e424284d9098e40ec817806b00b23d4c94180618546400a02cc46f11c2238c433890701da14dc2f44039809209b403a8343006a47044ac80f515ad00160308ea9000a3884826400580c23aa401c84cd033e001402c8fd7054e400c10881c31fd9084602c9170800b01647eb80611d5200e41539003000a015c0388139014208442df4059800a0164999905a80b300e4242819f205e1b840308ea909a2410c02c8fa90b1a239449e888080b31b5c0308ea9000a015c6d28da702b601cc10380591fda09fc99a877f06c60e3c1f24059800a0a7c02c9012833f01847548cd3097600e48264061800a067c82682991fae4c548098da500ae01847d48a5503f70a747f64061800a067c826926b20860a647eb9315202607ec0428da5035a088414e8fed0d4201ec030836b855e400a14cc19f209a048e15281232005067e0cf80050072134c264904305423fb414c902f0dc2121436b836b19ce4cb403f90130ad20da47d444d385423fb414c80390e06021400284e5055a16249968fd686d70dac159900286d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c89d44d78f5a1e3c55044d58d321a4c4bc87b91bad134e11384450886193c6b388c101b6134644e945e899b11d451444cb88ea359a264d36311ed131e2228441036616ba260c65d272d12fe04583a5040912f632f95288913338c342405185760f241a182e3199a014401a4473997a3064b178c9688af45144ba8a948897346421ed18f1435000e056863f0452000a21cc0ad0cb218fc11485f10ab6170c001c47f060a488427784f10005107e221844511810f7e2ef93c926ae25c430a88c51b8d0e3e1ff80d51999067e18488ad017903d607a819e871b195c1c4c2df23a90e06323864918910dfe6e685df147d0dc619191da86db169c2d18fb286d736346444369867a5b021b3c3ff0489016602c8367170605e45e0436782de05cc603405997ea2eb40b88c848007000c02c4045800601121b1c0031aa90c6e0018b06862f000c55540218006008204cc00301310c560018746861f000c6a5422f800608ba184c00308950c1e0018ab08607000c414430180061d2a177c00314e10bae0018a6c85d3000c52742df8006292216ec00314890b6e0018a3685b3000c3ea42cd800628aa161c003143d0b060018988856b000c4f642b380062792156c00313990aae00189be8547000c4db42a18006245a146c00305190a76001857c8537000c4c6429980062602143c003123109c6001873484df000c47841df8006077a136c00311cd09ae00188d684c7000c45b421780062112108c003102d07ee00186b2806b000c01a402d8e3e53f2001c00303f6159c001802d1b25082e30e91d483f7000c52541c387d228820d1c31b034642cc1498f0683470ab414a8ec4833f349c78d413f9e6e43ec281910081eb346c693863480070cd400140318c9235e200fc975228a193c07a824e8007000c41b801e804f4dfc9e440038006007e1358fd904da3fbc01387011bd60a5481e904f0ec23d741059054800700c4001831d04da007c013826b0ed604fc56183ed065629d42018281085637b454e88c901420e84448886f15de468c6898a2c827f1dbc3b5826d04d63d1429b800282230fec1cd403180624f941bf4031a7a6000c9e881111482278400f8027006248d42fb80a3155a2af40f2808d2ac50446088813d8c7a195c2a08a2482234f4c0018a1513c2007c0138031246a4f440518aad0c0202340d195cb156902960d6959e80070ccc001832b1339000e4d3840307da0c7421588c911224524052836d06fe372497789c302ca1e3c0888002814b02944ca8403063a0ffc68a871f027e04f4a2189ba827b2a1c4e4822b04da09c489d87ad083255fc8ba83951356107c6d640a58d621a8c35682ed0d520924b39826d04d602947a1876b1ea9029635886a30d5a0bb435482492ce60c7409e819f05b2070c1ff826d03f60bf46ce86a304da007c013826b1bda028405282430a7a46d47a284ff1fbd07ee351826d003e009c13581fb1bda1cfc050875b0eb2090c7a291b5041713fc81241fb8eaa1dac82c41c384da09ac7e88fe71ea20a5417e90470eaa41420cfc403027e050e38f8d14827f09bc13583ff05d104f6201836d06fe270c56e89830a063452091d14512ea571407ad3b91bad03b62ad85ed0b8d0166527805880d317c43e6925c80bf0cac02f406380aa165a02fc741015a196402f80690202018a034c3170be21f3420b925d06320e1c53383cb07be0f8403440ad8ab617c432c847d2b69018e3e6925f00c501a616195fb0bca293c38687fe80c7018c32c85f10f9a49741c683870ab6170c28b847d00be01a4afd870d0e9501a696e87ff0d9a1e743a540638be2156c3e6924d015219642e1847d00be105c3a0831507b20b0c527878d05de1c3401540618c764eba02fc7410062007c4cc40598c7e235c8a540438ef21c643bd4041906a4d8201ec15300ca20f201cc065015e3eba002c005204600e4826803d090a122c24e84a5094240bc81d8ea92086010c8018041027a28ea021c039209a0014811803d094a3aa4245902f00ee1284821848500c100f6021905300b200f475440598072413415982ad00b100f6021905300c63fb401e8039209a0014811807500d23f5c15382ab2006404c02f857280d3010c82980631fda00e48268da51b4e0b4c80182dd059a0ac41c0901280c700e48268295053601667eb82d32005010e01c904d000a408c02c900305660a6c15382b11d523fb47eb9013008610e482d8075007a00148118da51b4e0b6c187905700c640bc2608d3680c700e482686dd007a001481180632076135c316904303ce082c2b8908b1f51018e00284ff2045016601e8005204600e482680591fda0a84754857309ae34da02cc03d000a408c01c904d00c601647eb82ad1d5215cc03a805f842e249426b805e80b300f403180052046369402c830100a2010a031c039209a404c2df8d3c80b300e48268da51b4e01d475482b520260b3c265403d800a408c01c904d007a3aa415982ad1a1e400a01ec03d1fda00e482680052046018c7eb82a70556400c809813f1e4a0164821821706ce01a202cc03d1fda00e482680631fae0aac80985a51f020a9c801830720ae016481786e1000a408c46988d523e6163493f8fa90c623d4a031c059007a3fb403a8039209a0014025806320060ac41439013208610e497185a5097a165c24085c91959) (ReplayFast.packedGroup 6 0x814475843f022a047428447478c9e089c222844325fa10fc222857a8e7f197421f844119ba104c89280b323aa0c1c029901b0b76405a379c55b0be251222f7c5ef24991b8629b89ca8d8300848ea4629aaa60aaa2d1c1b90b46189c314862da8222bf2314c4c52822526452845a38372168c58145eb906e0ccc2f545a38c4e2c24262944314b913362b181d9030e4c721bec627145e0df432384450886168c26686290dc2281a314c2490d8113362d18a170c4e28bc1be8647037228a421f84450882110c49d866d044e248c50388e91c2a2744b498a1d099a14f429b8e3c8b47189c517837d0c8e1bcc50381b914521ae41cf859b13a21b7c28d8a108b3719748aa44c58c921bca1beca350372504451441b98c5206e4503957f06f906e63148627145e191411381b9146a1b2c6db41b98c5206e450b8415044e189c517864506fa13140d683af0c5a1eb41cb83c9105e4d1a262c6290c4e28bc32285a2837318a43138a2f0c8a1bcc3138629145e281c0dc8a35098a233c4628dbe837318a4210859b0c520df40f38627037228ba262c629140e189c517837d146a101c26287ad039a0ecc20c930f14220fa441646f1910625743da462986fa18a4378873f0c8a1d1c379957f132d1d1e322843f088614dc334891f11da0ffc9ff85088373191434c801500161114349869708821bcc336891d1252240c46885ad0b5e51a40dc887f1106250c4ae87b50a6e1cbc933473f8c4e271431391a315e2189c34286ea8e330cac96e46f1831e064431386f10322063421f84450882110c322893b1b1e35f438c8d828de31bc4578462986fa468c3144703838e0744184462986fa1c0c39f8181031a059421f84450e8e15ec47d890301aa063c31386f1031e06040c6816508822a440d686290e971bfc57247478e02293239fc0d50e6b0ffc11f46cd85b61b32381c70306f91c6625b84608e0736e432682270de613263138af109922a7a380d43f0dff03e407980348c531114526935714790a8e22184451275095e20e82a304ad132621f844508861e64264437d86fa274431389fb0c8a111422086290f5a16b442989210c4e19b44fd46298c4e27ec322843f088a110431489f10d0a276c1fe83ad0dfe06b4548890511fa15ec2bc81650f1e4f0237fc33d0c4e27ec1cb84190de62752314c62713f619149d089db0aca278c1d086b8833f03e420c863f04ae45340eb86290612067c26340f981f250e2379c44508861b86113893a898b191422284410b5a18b442983c328050df626281b306fa281c20c93508d730fb435c437d8b3a0df432284c503661594379843f088a110c1f6893b0d721b846be8d8f03d6162469746f3835a290c373c4191ebd1b7e1f483a30d73111422180d9078624ea2b2c3f927d913161be8441088a19142d78853124219b21bec37d0c4e28bc57884c51612526452b82270c9a06cc2d144c784d64a2a262c64b0c4e0c3c2638a5686c710641b1430f8cc20ffc20c830e86fb189c2b286b90dbe28bc52b84c506fa1b9c4e2437d8c4e38fc30e862306fa1bc63428a9e86fb15a4996843f088a0ff449f84670de223ec2bd816506fa08fc1e883d90196555453e46f18b3a1b8436546e78ad21674313843f088a1b8414086cb153e23ec0b9857a898b1b9c2ce85690c4e10fc220901b202e3a7426286128dcf1b9c35c46eb85022a7a373c5690b3a1b84325843f088a1b2c2d188fb0dcd1b7e35c86df0ad2167437046e783d215ea2e5c0772b32172a370c627087e11046c78d830dc235f236fc6cb123a36ca1fac83707e91b36209820b26311ae62b286b914ba189c5848645088a110434286df1b662a9c3d6891d120616bc0d68419075a4c3a35cc627088a110435c8a570c8a1a146d986cd14791b8625b86128dbb0cdc8cb46b98d7234e43d686850dba1b7e22284410b5a46446d946b9905e1a1421f84450d7215ec47e891f1b661b7631386df153d1ae63428627088a110422186dd15022a7c1f686450cda24ec48e89290786240c46886b88dbb1b7c32286dd0cd91b7e31382812d12271236ec44508821b3648e89030b5e06b44ff46cb888a110c32588f48c5b1114220862c8d8b194c41a935a898f10342638d708d8710fc22187668d83264450b8d53140d168e22284410b451af64b585232d8503b632880ec82a318040a846a18c9e089c222844311ea1a84447956c8d7316bc0f584288d6715cc358c5a71bad1ab63e684388d530c1431c46a390864cbca2b46a187da110c222822711e625c440784071182227446786990d1e35c458584d524e61e6a343c8d11a911a1621f844527921e649004635a036183475146278c4e4f42319c63d275d18c699791388c4f180491a85f7106a189a316c41f2661189e21f84412062409430ac46108be0064acc45ed844e111422194092da117a60c082dc8bcb0fac1d192b7211116fe21f844502e2253cab645b9818a070436a831d2be1169638f87708a370cf4a35445d88ea17147a795330ac2158c3a8851b056a117415545a3883e24142d7459b9aae26422c6c83b2161161e32b863d0d0d15f627884dd09ca01340ef45658c9a089c22284430baa23042b24573844e1114221861b114a093a2b8c47524e2519a263c89f10a6131a2b3d5c5049e10145654565920a131a296c7c52499136e19181c089b3)) (q (ReplayFast.packedGroup 6 0x173c21f84b702f605940c78353152e2a243e2882b0e26409407787f886a710fc222879927920a9e8ff857e82f7045400884b707da17442ee856903ce173c21f8015000e1114264896712da25bc4b988ff11de2344240857f09aa05ec1209021096a4cb47ea8353054e10b2120c5710da612e48da845f0f0e02740298223047e09043f483c70c3a20922b8c43f1056409226ac699087e1a4c347887310ea254c49c87b30e0e001425a878709721f4c81244b98da646d449f87aa896b10fc220902d204212e482544818bba10fc222844108861e3c3cc8575090234bc7bb88f50cce14247bc80bf096a4fc454444c98ad2001c349868f0882203c9e4878f0aea12047bb932d1ede09dc45389390e0e3df425cc4b9238d12de1f685690b9e12dc40793c90f1e15d4553818f0772279a25bc43f088a25b44b788ff11de0ffc25b93f1047e135455344b7887e110c05f80d50dc214220dfc015001610140df8572876b0ed44448b030ba22bda008c115002213242b891a30c8e132426285710bae17442e78ad107ae12dc9c885830e264f8a25bc5310a6e12dc04f89271ada072c0e283088b07468c55b45718bb217444f8863f0bae27ac2e787130aca278c9f185371c7e262a262c4450886089c9b284c489ab0594269c7990afd1326323844508861324528822711ea230448e8979113a19bc9fa945f0a621ca406d92df0a6e38fc4de44c989922afc6a989bd0c8e10fc2228441088614dc68c891d123e23d44768d831afa134c6c4850913f212d405f8e2d10864492264c4c9137a13542ef969115d113564fc84d523462ba226ac9f9137a191c21f85dd15aa027c2b884d51af915c61f68407088a110c47a88c1118e259c4bc89b3102220742a58713063a00b226ac00b000e1a4c34784411b06332c25c80931b2a217c96344c9887e11040dc8d831afa134c26a8ae90bba132226ad1a313f1134e21f8d7d0882360c2f184c995aa12d429b8d88898b103435944b7937a17444da43d794a2174452643b5957e174455b41b98c8e111422188f50177247468c40118022468c00881150176510c0dc421b8166086ca8b8047006906e62ee85cf0372063c19f93f107ae0ed410e822303a6011c067803487af456c30e861f067e12dc1eb8a46896f191c40a84450886089c20688c112f2227440d87ad0b8e06b42b343d7a7e2063c1dc80cf0132088a0dcc647037211142218a89148e4f2411393bc8373191c0dc891d12ce19bc9e48531147a11d426941b9888a110422181b88377063c19f93f10612074c04a821a817700443238445088606ec05d8ab71c2a293411388f507872474299866e8177079c2ce8647002a002c2039443149a15cc05d895f253e06fa0ddc01103ce167408a85e71212243c43d8953127a2b440f3859d0c8e10fc00a800b0d261a3c22080bb149a06ec0e78f9d1f3e12e43838fa481771114221822711821352008c647022a173c22284430022178c2ef86ad15a2510c5268227081a23d448e8647088a110c3378531017623044bc837d903620743d687290ae102ee22080ba837323d405dc4751b0502de32e93a10ab618fc11480bb229610bc2c982410f460f1c1e7845b0b06475405b81de817719742ad81890336032405d81df006a11ec26040c98cba156c31f822904b2453457581df07ae4ad2008c11506fa06e44c586470b9e10fc0088007088a1a4c220844307fe38fcb4880d5047e187c4f881650bba27ac1e188eb11f61424283857f01921c7c4318939066a152c389888102961dd4291911a87871114221897511ea0f0c706881a86fb06e44c5843f088214c429989eb08ea40c480b8e3f2d22035419a868b265a38120dcc647087e111422084430a6e346448e891f11ea23b46be8da91b06362428484b50ec602fc8d7876f05c904560dc837d0b46045434b84b70992510c26289d48993191c2228443127617fc6c744b78d2e191c21f84450882110c26284c9127619b41df891f2292203c6be8d8f1b0612dc1f391af1ad64c8439f8d2f06b228f2264c5ef0d0a15a43238445088624ec26481650dba2a041fe843f088235f46c78d83047e12dc99746dd8c8e0e9c35c45ef8bde1b7455b45ef8d2e191c222844312760f0c6a887ad0dba17bcb4889a88bdf19b449188e90ab610fc22096930bde2aba36ec4450886191c49d83bf0cda247c8a4880f0786354434c86930d1e1b7c93a879a8d2f191c34b8a970d0a2ba42628a5107fe090c2f589f90dbe2afa34bc647088a110c262893b0cda29441df891f2292203c3c7869727422ba234bc3fd099205942f58abf0d720e7c9e044c9887e111438e866c822b168c1be81b90c4e2bf408a86970eaa295c113864f099227ec2078627106e1b744e283a50dd513263138e2d09921d7e140894913891d561cf883723991a5e3138afd158a1a5ca218a568ea3189c1d1915513f51a5e1f684070bda231c215864f044e1a643498697083e25e444e93d7103a517c0068747928a1ee22f6c64f044e111422188f4822b189ca218a570c9e04542f68ac4823b193c2f641158c4e510c52b864f044e04544fd8e2d09920ed42ff900c822b189ca218a57022a0474578874702e62a7c14089c501aa449208ed21f022b189ca218a5702ca1d1c578863f022a38fc4e24115844e193c20f889d28be110c22288f5110e) (q (ReplayFast.packedGroup 6 0xebc66a40078006189c1408006823b189c0868b090c9e295c3258afd023a1bcc578411d8c4e000c21f8445023a27ec0b881bb138a0a0454f95e5112623fc26941bb8006189c08e89fb033a223c6e6419d8c4e043458485ed1aa6295a08ec0030c4e047444795e50ebe2a7a08ec627021a2c2400182250bda295c3658e1515f90436a4c810c822b100c26d410d8c4e295c086864d0c590436001862710662b142218445044a23d44478dc9080a15cc0d68967118e0fcca968d1106ae27fc54f4007a1122a7a001c627000e28bc08a85cf088a110c0018af1033a295c113810d15fa174c2ea864d15b627ec47a896727922a7c1d9818f27e2087411181c7019e0262086c627000e043408e882b161104760038627022a06ec4fd810d033a295c40a811d106e2b120ddc627000e000c578819d14ae28bc08a85cf28222c242f6896727922a7c0dd8281138904363138007043627ec0868627000e000c578819d14ae089c08a85cf088a110c32785ed1182259c4bc823b158a0fb49e4880f1bae2a7c3c787ad07721ff211dc627000e28bc1fc93468437001c313819d14ae000c578811504362a7ca088b09023a2b143138007145e0ff49bb411d88861114113864f11822274211856703e6047210dc17306a506763138007145e067439a8627000e28bc0ce800315e204540b2821b078e0f4c122862106a62a7c0c78187033227ec16185d504aa2bf405e81de84370594313800704362b140018af1145e06741a98a9f07fa063c0c38199048a27ec30e914d04821bfc4e2421b800e189c517819d00062bc42099125231618748a6955502ca189c0038a2f06a62a7c08282ea833b189c003800315e228bc08a819d02ca08f410d8ac504762bf42ea89fb22b60d4c54f423b882619743608cdc8437189c003957f13f6001c313800315e204542ea8afd0cba28bc12080d5138906760038627145e000c57881150b9e067430f861d01aa035c06789c504762b1412089fb05b6082c12c83d102c6086a120c627000e000c5788281153e1d441e0423b8c4e001c51780cf01ae045418386cd15fa17544fd419d800e189c6fa8a2e8007189c0038003145e18fc6fa419b87fe0354123411f811a3a0a010c23b03360324010829b00fa1302001c627000e28bc08f823b00060d8c52b4003800e189c0018b090cbe189c0038a2f033a2a7c0c889fb0f8e585c56284390a162bf2001c0070c4e193c2068573035a28bc08a85cf098a2bf40019290837319740ef825e823f189c0038a2f0c7e0d9a086d411161100466de9660800f004408681150b9e001c50e85d70bba28a451186592822156c51a8647023e2644b478a071c0e0f0a08fc011022a001c50e85d71452504451a85dd1446017c506840b0c8e156c0868539023e107c1df8227140e38541b88a16823f102c323810d002204542e78979113a206c56787ad2496281a003c011087e14f41208a2904ee001c08f81b9097635f20dcc011044e281c08a85d114461c4c2e784e708b214dc1468e59146a20dc9f18a16823f00441138a072d1a2642003c277002209045148645021a111422181b9023e26444a48a17000e20ac3a28a3514221b2c1f888c112ce203c4bc83b30f1e56f46794007823e1c4c13b81b9090a04340f3800b000e0cc40498eaa86631a4c347885f127a1c1c827411f802209045148645023e33e20dcc10d002210fc25d809f13224094008882b037228d213bc011022a090451486450a7a04342e784412aea027c4c885371c7a047c3374241821a06fe23a8af882f70cd4450411f883e247a086c01113a2004408a85df14461764514855b0bc628742e78e10816f50c497040158872000ca1285c4802304540088015016e043408f85df0bb22bdc0758ae8823f28044f880eb0ba227e2086c0b70d321a4c0868a0113c627c42e889f90f8a047c4ea8649000a1ecc44281be823f1f14198410d8bbe176457b8ab715d21f140868331149904362228443044e192420288f50ae6231c0f996d0816f02dc1fc811f0bb204343568b02823f0fe4500810d905e4dda05bc5cf087e043408f8a01016e27e42eb817b13d5047e2e7843f0bc6176408f80b715aa05ee415828d08b2409205bc663016e1f142ad86bd0b85047e57180b7160504369d084450886047c52e8a0115962a9c1138649080a23d4086411fa742047c222844302fa089c32488f5083e231c44e817b13c627e489885a70f8e00120bec9d50bb229420bdc5d9157e2a5c1d196d0823f1f1421c40ef87da0d74a9640538c920fb4202866f0856047c128401582f6045400880ef2742063c02981e706f60d2434c843f002a001c3478f75204205f42c589510f35014e08a801102f603bc9f880bf27422bdc0c783fd0692079c21f8015000e1a3c3c780531afa3dd40be858b11520904a968ab704ee10547e382d122ed090621f84450886259c4b788f511de199c28440ef8b9e10fc1da91a315ee20ac81280ef04810ed62e791a3087e110457b8a8f10564094818932d247a0634984887882f7045400885690bba05ec1da842d28222b2ca148ae286f74cb41dc837a885b0454008856902f60ed42e7842d0901014e02984668903504456583bb071510b63c7843f088a110c0b2818f01de15fc6be88fb11fe23d44b68649279228f46818aa682f704542e885dd0022) (ReplayFast.packedGroup 6 0x15041988def16350cc60868b3d04ba2d2c0aa8b75066222446e6800686632324193c31f13650c560aa8b75021a2cf4183c4130b1905560aa8b7705e70434a4c8b3c837320cc5bb402d80b600b48724155800605545b08407021a2cf44dc825d16960c7cb6d890d1a2a1afc463872112ea4f5c40e86e50efa05d20aac10d167a17ac18a8b77165a0fcc112810d167a09745a5840b03722d8418385310a66155c5b489791192247c389881d103610ac214866d0e521eb418e82f3073e173c3ba87ff0e3e1e3c36a92a729be13dc4b388f5117a1e0c0aa856d069622e419d41b9906e06e218ac82b037306e45bb810d1a462cf2183c403165a0b0e1f98255863e476a0dccb2d07e606e45b082c3144219bc12a831d123e24a45a58891229223448bd8dc925de35241fd835716ad0b0e0dc8b61165a14cc5b4855712f2232448f93d71a9219b43d6839f0b9e2c1212acb2d07e60c7c51041b9821a34fc59e4169a4861cf43de87c3050e0c043868770821b05a4415810c82d341ac086c00302d22ddc0868b4b0c9e103411389b91a6a2d844d98ddb07da231c464914512ea517c40d881d0dca0bec39588b50f0a5984a9686bf02eb49dc965416982d22d84086831f169505a60b48b57021a2d2c5bb845712ce2474447831d0c9e4f245b783f102ea2cb49bd8e2d16ea19b433788111da614c438f883714c505d61fb8d1f1b924a9c05f816f0e3e2c6c17388370776528a0b4c10d169605a45968175063e2d820bacb77021a2d2c22b891d063a193c1db937b16ea19b433785cf0a6214cc5b48837199e1c4c3bd92ff0ef21bd4143416987f604345a58b7708ae259c447831d1a3e372495392ef017e059438f878f05ce0f641bc831f076e2d82086cb77021a09545ab83f102d20c740ba8b610576103420b9635118e20b20bac17503722dd2151c2bb082e458c8a1948f135e0a2c143425582d208a414e4169965a05a45b0831d0c9e103415d825516ae58a440e8729054645ecaf583c71a9258d446342a3913a517c146c0db2a4909561f5864f081a0fec8bd8979113a232440d95c508521eb40d6839f25ed05a6af98b2c821b2ddc086816916ae2d8417689b90377000c327840d07d210ac4638975103a206c37293bf1a2a1e4c3cb892c837320ec295416993e605a20bac32d07e2104432782bb2c6a24744b3866f102214c438f874114a505a6001810d16ae0bb45bb840d13722cb41f781b916c210ac46388c9228a2244ae2945f22665c040b48175007106e659695f316ed05f61e59624821b2ddcadf8b611366231c20b833d075a4d32005c3c72699001e3628b6e800705f40dc810d160606ec0018007044a1114221800b1402176449d400b82fa06e40868b030376000c0038225088a110c0058ae30bae24ea005c25502fa04340dd81b900060b0c56583eb0016001c1128445088614f447a888f123a08e433780bf024a272c04f8d6c84ab05f40dc810d160606ec00182c315960fac0058007044a111422182550bb2280447a88c70856100ca668a7a821b06e40be800305862b2c1f5800b021a2bdc12e85f114f6100c15194f102ca0a32151c2c3037205f4565800b04ba0c7c53d428d80060b0c0dc8acb07d611042158d15277e23243c788910b2e08e4146850313960cd42a2964b219e11d48d7410d837205f4005800305862b2c0868a011b825a3c53d8115139509560018007044a0a8a120c88f123a259c120417da932002e12a800700160c1c1eb817d03720c5c52e430784aa0c1a005c25500162944183c1b928222972005c00304aa0b0c52181b9000e1a6400584450d2611043228db30d72247448f8903112216bc2d691330de23c5a161c255037220cc52e8d5313960a3600180070a6e1b0a13bc6c906290956003864900060894222844307e6186c479841f113225c448f824193de08e211ec5cf016d06e600183f30006001c0dc88990472191c2228443288e247c337822511e625c4a9a423baa6a5c0210dc3572a5906ee00386450c8e2c0a0dcc003000e089422284430c8e186a08ec2e90ff61c34afe81fa821b001c00185df0b7d001e00181bb0c4e001c562811d13f60fac0868b09044a33fc54f83fb0502271419a821b118e232436588912292592c57e8239102209e405f871f01fe0b9c1e982bd0371086e313810d161204744fd8003000e2b141f584070df506ee313811d13f6001c562810d1612000c3508a56833b156cb32411d833a189c0018007158a0fac0868b09044a111422188f5111e231c4b392ef10221c7c0dd8a571a92047411c915f14ee02fc1ab86c7153d06ee3138007158a000c0ce8443088a089447a888f2a325a344e2419d8c4e0434584864f0c96295c57e968f1b82271453b8627000e2b1408a8002823b000c3138007158a0fac0868b09080e0894222844311ea23cc30d88c712fa229421590c11039001e0038627023a25244fd411d800e189c0868b091aa6295c327840d023a2bf40d98572823b000c31380071aa6295c0868b09081a193c0ce8573111e06b48448a9f0f9a0ea2003c627138a189c22184450006089408e88f5111e001c4fd81bb2afe295a0ddc627021a2c242068443088a189c0868b090006089408e88f5111e0a0454f83ef047202fc1fb800713f6186c45294870ae6517c53b81ad01b61044193843b086a)))) (q (q (ReplayFast.packedGroup 6 0xd4e06b803485db0fac1f48bf68543022c1d28202807b0bb401e82a106a6159e18e938e875f0fb4af58d1086a70a84003832506a60aec2b382a1063a001c6538c370c9214dc337891d27c20eba2b6c91f125257ac343456784ba0d4e1508007064a001c1a982a08aa7104c41b93e88a930fbc11c44378c1e18ca150c2a105db4f4c01e4195832a0872150c43705da0a842a98afb0a92312c9f084d3197d154e15083ed000e15242a980f10972136a2a9d3e1086d152612e84368a571d1c3974437807a001c150843718ea1524201852b18960a046498403277e1e6465c84e3197e090c39e882b078e209a2a4c437054200f463a8403000e0a0464994d5197e26cc4649149279232e48d1852b8382305221bc2a1007a001cabf83ed086e514407884db8a6e476a06fc40701bd13161ff967a86bb033c30f82dd05b6058a150c03d06ba267c150444782fe1102150c35d007a329c00382a1186e192429b866f123a247c4489149116230042628ca9088e0ee463f93c923463282262c32b28fd0a866cf8ca91a32247c4489149116230041ff82a1048631fc9e48ca086c7226c9e442cf9122438a162c2c5059e0f921aec03d2722001c6538c610a6e55fc61b835d0c9210240728ca91b2e05a429e808f193504a64768508807b00f400380bb02520d8c5cb89f5098a2e944e78bd109ab0c94269c64f080a0fb468a93bf08561c8c39088c712ea4f5c9fa86e50efa110a264c0c5076d0d8e1b184c5822a4f945c344438e5e250c22144c1900e46f201ec129017600f41958007106a52ea25cc407080a313225bc77d027f1ee448a8434807b04a409f80ba8007000c01e4039800600e225ac00312c912060019612802f000c00b44678006213a222c0031079004e00180128887000c47c44418006244a21fc00324ed10ee001869a886b000c48842c7800624aa0bfc003109504fe09f8007106a22cc0bf4235857a0b7a0bfc6c5106a15040bf8c7718de101c11a85b90e2631a20bfd5191122232444a886d018a20d41f68403064617940bf84251366325465a839f0c161c4c21a880125fe1e943e58300827f04fc41a80070a821b144599235058e10ec5f68c6f18d20ffc3518ade887751a442a843a858f2f7c31882c688770c8c27180e5196a10b604691d0858f311456f8c3e827f10b41158835000e15043628587181e2fb46e7832317ee345438f83a708320eb419e813f1c3e0b1c8614437880a100c611442d880604f45f64129825210b45dd4129885a04a221ac60b2b0d03d607a8d1a885b05d405d441f8f32595a0bac83b2ccd04a60ba8129017510763cf87a5056908d606285350bc208d2094c007180204a461b88b1111e451420e8c61139e0aec19583af875e32a220ecc37290e263c65441299802282c654800704ba04a4630417f811a596a094c8b1111e25d4205889912e64bbc3c780c5112a21b41f9883501160c84094813301b614d464d8aa10c161eb440c817e882b05c43dd43b7a26e347a0bad3e50175030e1fe804e817702ec12e80c3179e34d465380070502324c1d183ed18ea100c1918425119222440ba9089182905d60618d35000e02ec5e78ca70502324c1d183c1061e32e2061cd350176001c0618bbb02ea0d8e12e8ba482eb51a446788c5293234645e840c3876e02ec00380c30a6e0974a4c8007064a0ffc1f68007144231dca3488cf118a19c42ef83631975037e2018c76818702ec12e80bb293234d463083b7000e000c654840b28822aec68c8537123a247c8e7897522921cac396881b018631fc1f88811101e1c8c3c981748187000c654840b2882346448e8975103614dc8e7872d0e56248c436891f229223f455d8321011604c409980df01c602fc061938519425b7420a880d0e4614142bc87830aa64f6a20ac0030efa1e540ba43d786560aec1ff841d04564ab4a47953704e20c646c3810902060f5ca7243f989e238ca1ebc62306050ede69a8007017652641db825d07ae0c94a7b811518ed0f5e65483cb9162224448f8d18876f300460b833b04ba2fb20d4c08b03510ed648e891f12ea452440e88110e521692198c83706610e3609982f902550cc619984368177001c69a80bb179e312ca288ca70502324c2028cbf09c62c2c63a88c7082e0aec1959634817734d419893e1000e34d4198838d06f6001c69a8331071a32a415d832b01760ebe20b9634871b30dc5cb8c4d07da101c1958325074e2c0468a8a21200a3fc4394871f0a621fcc3ba4331a8a20cc21a9c32118c105a641581688663001c0788353071a0cc21d4c3ed00610cc665483ed06610e361ae8c6106f70fb41928d6886bb2b3c092d145017504662a48119022e0494b524353986e308c626833b87da0c8c29b8a20866331dc6bc8ca881570cb40554315867a374a183c0e50812022c1908d96801b250400642f38c7a183c9f3404f8c7a4d24217804f08320e340599086841710740e683b319aa0a2c1cb81b9850e01420aad55322b64fc40c7861f019e0b6c10583d102c60b72086c3b929d9001e179815516ee191c5ba81b9165a001c9e98b1a800f05543238b75021a2d8420383071bfe001a183c10d074e2d820dcc15516ee191c9f28b74821b043459e830702aa2dd432381b882ab05545ba831527ca2cb218ac15516ea0c545b08331131e2dda198c15516ea) (q (ReplayFast.packedGroup 6 0x54b40ec831d08ae036438a86bf0efa0e7c3dc95f512aa266c21f40218042197425982b1005a003c1ff83ed00f61f346cd9155289207849488a0504b6187c03e96d900b60d4c18e871f0d7a0b9402a824680f70fb4203864707fe173c66496d900b603643d6831d0e3e0e7c6cd81e128d60e6403d83d906860d4c17344b38c8e0ac4016800f16ba14cc337891f22921c442598015166d12ce00782b10c8e00b45ae85330cde247c8a480210e210ac6016800f2b2e146c5b28b7316da0fb422885dd0a6619c4491892911d223441f38b4124723444157c2af056212ca28dc02d2b2e003c114859d07ce146c14e85a304b636fc48f9149080e439466486e52a5a5b64b30877d0e2a1ee4b5489570a76516228dc3e7005a565c366800f16be2cdc5ae840d0bba14cc55c945908f706b406d868687cf0eb428d402d837e00b20eccb3b27922cd2016c6ad0bf6003c01696f106060764a4b83e70f5a1cec203864707da57146c0889d073e4524a96878f0e261ffa1f3c227080e191c1f68dd7249e25e44be897f2292231446896612a5a19bc21484f503e623042b58b1886072c7c2ef8b7283b30c0c2fd870b0606003c01696f1080e191c1f685fb07fe1eb440d897912fe452446896612a5a26cc214871f0f1e0c741f3845d0d32076411f82e500aa069a1f3c39f063a200cb0285828607162c6cd402d8bf6121400794430aba19b448f89290e264524468903f0e3a036c0168b652a5a48fc3e68004805b1c4c2fd8303005a1c42181c5fb2aa61f3418181e303b60f9a181c5c90de211ec18183668e3b1574336892911a224748a296d728be00b459b45838742160a016c40713660fb49f1831d0a6200b2388cb5f27922d42385c65f24991bd61a983668dd71bac8f546f18c3e4bd2375d3b129d10f7e58f8b7316b605cc58f8b7307be2d6a370c33d07391b7e2038b0a8dbb0c941908c648da7358c33846cda4da25da365c7e70fea0de2363c00119811b0ea108a7f14f2440a17fc2ff12f91a6606786988d830aac2b192b10b891af630f85630ea51ae6385871103f51ace23e87c90b911a862f185df19611a6e0b983de8d33035c0ef46978c4202f2349c5610f191a3e20396aa8d1742fc2e2405392ce25c44b99145118a2344029437187d20dc20e4c1d30391199e2ee885086a7033c1a940ef8cb21714a1285c280630fb4018805f1751003e077800f06f6199a343ce0f0d0a1f2439c84708d0b0a1c180870d26d918b620286490bda196467c891d124624a4342914511d223442fd9131161606b46488c8b0f9a18b423485cc8d0b24748a29131035a4b5a2f6cbb50bda2f32333c649045214dc337891d123e45148a48acf18ca1f3414e843919064f2465240158be2156c00a400f81de0dec007465f87fe187c2b18367085e035c0d3400f81de003c2f885370c920496337819d1239003e09280ef1a3224748a28975159e517cae28dd727ea036c3d687290c2e14dc00746179a3224744ba93f50e52375c37287ad228a57140d6945f01b6248c474891f2292167430b8632801f06b409282292aa6383c33385fb0cbe4b0423f80a30d0a02340078eaa8d0b0a7462e46678b92199c23a89ac8ccf4114819876f0a4201dcb1f465f973e11c495683008c6731f45d592c108ea11a463d862d88a25a4a30bc3f12792203c4088ab3027f1afc3c98721027d0496077837b024a168c1ff824301de19246418ca50bdb14dc2f6412581de04940f385e18b3a113e29b80e19a32499cb52891d123e03848a4801287cf1dfc1fc8034802725d46eb9145226254b4b30877d0d7e004a092c12501dd0b7623f955e824b168c2ff84c507fe090c0928acf28be036c09482bb07f21f341d996810b5a00d2094cc510bc2317a077c3e705ba510c1ff82290bce2e6c29b862d1892156c31f93a10be20d9c2178c31017e05941d180ef0f1e1644227812900be309a094c3ed0a6e0c8c201946923b6232430b81288c5b177c338891f1252452446893c928d230c414e8c268a571b94b30952d0e421e4429546299a3224a446896a91365186e46788c51a31179e20386470a6e0fb430d43e785ba510c61d8d19123e4524476853704520f9c2ad863f274217c41b38c29017e0fc4407878f0b22113c28484e9060a48821f3c537172230d42f385df18520f9c2fd853d20650f9e5c883e71866023422880a91d39189e1f68a208bdf0fa420385371a322884494832311a22c2c5d145938bf6164a1afc5e718510b761ff82430b460b7435782bb0bfe13142f78c3b189230c41f693c90f320cac4b688bb0f9a105c1d9968119ca0d7c1c545ef8b46191c2f78c2907da101c29b861b864a476a2f7c3ff0486179c26dc32509b517b654c866e89b7101c32383f109b5179e61a85e1a79216fe8c68d188b7311fc2e445af80ee172211bc533046d0d7e19c835e8393072401a435f87fe05940c0835f006a09cc06782e08b5b07240c0821c8b47554c2d145a5a462074c7a745a3831e0cfc9f880cf006a074c2ff8d0c80430ffc31f85f106ce00842174303819e0c0a2c9c53d06f916363bf83f88b1713343144583863e2d0a16ec4c505b902ce2ff84c5287a073caaf8a05249601f430f803501660d9a16ed43b07a250f40e7810505ba17a49fe445d8a7a11722b9c64910ae2b3a2b8c0250032069a10ac0490429) (ReplayFast.packedGroup 6 0x1f342ff80292abd04be002800f2886038409285ff282204a42c1855d0cb2189409785330e1a1c243378301123a158470340e1801e510c002941101c206f429d835f0bfe41142ee81bf05250d7e30b807a84371ff40e1c78f2a5903860079443000a179ca0880e1065652ea092c1a50a363e0a002c00f000a162c018c05f0be250440189423024a2cdc5b29427033a0f0c5ae41258ab619640928d19123a247c70388912d9d049661d8c6500d714dc2b9403180be17c4a08803103ce0764035855d06be113c09281c3033a223c46389672266086c6a441c3967214ccb5481c2824b2d4c0928b34889f2c8459481258a6604921afc55d16822cc45ad8b6d0a6619bc12dc91f125223441d7406b80be504407083cb2822017c070859d00d6096a0ecc05f0be2196423a853d0e2607643df84dd08b20ad2035d41100be03842f8835f033a231c035435f97aa2f6c29983230385096e2278bd681c3166c08c8115184d00c62f894110cb200c42ae80e1080e096c29e942706fa2c84b148b3484b70384203855d0be20d7c3e6925d035a11bc1f4825b19fa2c3c89896511b01096e586825b164111be5898b3504b7178ca1640e19682101412d403180be50442f385f10ab6137c2cd80311c2211bc29b80e0806300c45cd459b97e20ea45f144df89be2fea2c5c6f30009137e08a8c5a86bf2c5c5948cff16a5096e58f8b3119fa2d6a08dcc9f177e320c60280e18bc634ea035c32513650016007806b000a17fca08809d01c204bc3f287d90e1a1c24180856104c103862ff941101c2508c29b835f0cde247c491889111d2096c29d85dd20661dbc3b48ff9207e137c81485171e9a046c22884b08a770f2c5ff425b91623012070c5ff2822096c30d80e10a6e191c2ff866f123a25d467987ad23da07542cd425b8b1614ea04ec5ff0cb211d429e87132aea137404e825b06561d640ec458b8cee14dc2ee90330ede0c947fc453b98920464609435f99322ff413ed62f18f506f66528c832c5e3012035c005037a17fc0e7845d060a504400786650c8204bc035876f0ec61d5c2de827c85270f2c5fe427d8d66117411586590f7e17242e283010fa642fc360827d05ca4cbc36c412f8c4a04a40978b510cce2d7a097c6250a664f8a094c69916e501ae00786650c8200140de85ff039e0c14359825d045601ac323835f0a6e04a4337840b123a247c49191cf12ea21b4394881b1e9e1eb492580b70a9e158406d86c1050e0c0413e87751f960c74098812f29060a4c6e890ab07bf13f4460435f8bfe14dc9f141bd8bfe073c35987d90e1a492c2b0830081c30e7c347406b801e00142ff81cf08ba0974a0886770a6e01ac2ee81cf0bfe3ef412485ff03ce167407087cd225103863488885037901ee6148c350d362e42002d443000a17ec18287f50fce1fc43ed85cf001e504432c859d0cca190407085310ede1d8c3ab8671123a247c8a288912292573c03d83df0b9a4b0431780db0a76434c1af453b86ae1924a1785ed190634ec602435786ae31221efc1ad0b6a14ea03dc3df00f61c4229dc53b2b8a0d7e2f3835e8a77162c1ab86490c5a17b46e68c0486af30c434d8b9a81c319943208305034a16ac1ab853901c214ea1abc1a50a3614cc7bc40e18b6616ec2e7859d0a7219c47bc8d8b2072402c7d089230b6e4ac41ab81eb11d218cc5c780e1176916ae0d286f50c4914ee81390350a76122c23090188a77409c81a848b093240640268ea0800b1964007800508ea14f4389957509ba013408b82ff85fe096e99691b50e4e096a17fc75901423d3c03c852884b74b7417290790a75045e29e84750cb211740ef810529dd016661e85df17250016007825b2886504402c89ad000a17843d682cd0fb219dc2f7864705fe4f5a02cc1a51ef61bac02c876f0ed23fe481f84df205211fc28b8f4d0a42045c2d58f1e89bf122c24c8634800b003c12d9443282219644d685e10cee001435985c70ac20a1c180870d09be17be38c85ee800b096c2f08059000a06942ce870b1eee1ba423688e311ca245449e91210d1a1df43838f7f0fca3df2385c1a500b234c43328641060a144c38545e18bba178c5e685e117291c2e0d286f48bdf26b40d285ef0deb016429b8f788bdf17742f1806b0bde2eba375c1a51ef640cc29c80588dc3156c2f88e108b6f14742db46bd964e57945a84699966258bc5ad462596522d9cb178b528b7b145ca1e45a5845a569a2cdc221289e08722c5cc4922623292237cc9f18da0454606406b9826329408a8c72805b1674236846f0dd201ac016425b834a096a2c1cb21166a58bc59d425b84b6146c7bd453ba63e149a28dc62516562c640b78b5484ef11d4a33951d04ee1392259c2e705ca01543bf42b18c925a8a007d411001d076629e84750b4901f60f181db006900b600285bd1f55008618886e0801f003c01682b100422d945b68b5b07da14cc03e855b1be217c43758b1f0bc60e8c338892911a23444a248b4080fb2d6c5b983df0bba166c2ae802680430ac4016800f0966008403e8df10dd617c431f855b03b2005459c85e3161d07661f684070c8e36fc66480d9123e1eb41cf91492a5a1e3c2c8931b0ffd01f62ce807b0bfe1f340ea8af914321bc404191ed0de901ee203864704b636fc66490e5123a247c49486e5229223444d983ed00b6))) (q (ReplayFast.packedGroup 6 0x40fc931846c80f3196423a85fb0f7e1f1429694c324e227dc2b1946704ee01e43a186b90a5e00d407b80a081c3001405bc531002717ec23a87132aea385c009811709ba14bc48d85b90d9e58ca007cb9f170250442fd8bbf1c2e191c2058bb9001e164a056c3f30506247a009c65d08ea17ec38985270afa56ea002d4430b3a504400280ad002602dc070411b8e421c8c25b40e1984e101c32383ed1ab619ba009cba9171a101c32392672d4a19bc48e891f228a45241278065002502de324866f125223442f740ad800a5044a21859d18ca508c5328b9f183a10348e78d430cde1b9448e891f228a22448a4824f036206bc01b8be7015a31441f88811027e203a056c40d0cde24748a2824f035a0ac406d9597075a0cf4a7d8d1d236a1a1a01bd2ef0efa347c95380c701821c843918446800b02dc01b80050c8e166a002c0b7006e5044a2185ed0806001419a80ad01aa0ffc0708357186217c431f8b0b0022091c467871f03122314259866f0c861f3409240e1ab2e31242ef93dd04b102b6002833508062f8c67e837f1862312470785f10f4e046c3218545015a038481e828706be018c277411b88060fb412a40b7a8865044a1180370b3a19bc48e891f12464514474811b0816473c6a187290e5a1eb422682270562571406d81ad035e0fdc19394c32582151423492e1016e13a42e785f1118216143c187b912aa22fc228809109610c9ea219411284611341fb811b0cde24748a295c5035a102c8e782b105fa036c6a187ad0e52383c32c94c308e24b042a283270b1e02dc28785f121fa1a12226c11b0816350c3d691cf0e52510ca0894230cde24744ba891f112200dc2c9844d00f610e425e444d800a1514a0e83351c1e11bc3a280a704f20eb4226411ba8865044a11866f123e452448e914518761024158824f01b606b43e694c308a6320c08d93c908723292229c7cd29860eb434383fb067a374c366843918090c9e2a294832159055e22a8453088d00dea089443006e16740ab8b9b0c8e19bc49480e991a20c9a01bd4112886508c4ef8bbf1722196420591cf1a86089c33782b10ae61ca4395872d123a247c49180db01d2039c58a85450ade451447688e90b1e14a49708bb7049e381c23484e90b9e23040ac87830be22ee422885070a1212c425780370d6e111a2f7c3a72da117b6324859b8cde164649488d104b1055e20286490cde24748a2824f1252234448f91492d4a03a41138add07da203cb6882f111861e041a681568adf14fca8944bd97b242246144421884203fc25e44ef8be21d142cd80a680c7034c03182e485d317c4056855b25c24b7c27782e90b22563c99f934f0ee9018e8d78062897b1cf42a2856f0979178607f8d9a8b930fec16745c7873e133618e82ce84b30c7c9d941df8a96298a0ccc0f701f60baa064c63f0cba03240688aea81971974266819901a2032c37f81df04b1066632e84cd03321d2c0ef86ff0b6d06661fe8199047d16de8a683d30d2e2baa08bc5fb0e26045caba458599321a6c63d450f8fba1fd42e340878576021a1e6c03b295e0f32021c3f9015a19642f8855b045218fc6f885b705d216442ca867525f224c436485850086143c3b942cfa2920b3a2e1c04b089916f61a281fa889b0124226954080d31964056806885130a247e545b9809a46d2167d39d059d01a6a5e80688b6f2024ad845b5a35e37ec1714295877a3c3a144c8dd212a0a5486b41b980e656ea043c2890372021c1f241b9868a0a2c0dc4223813209b411145b39142520c272416387b2058c3bf45ab8cb654aa2cdc07300ee4e5a2c1cb8d1bae2ea22b0c5610f9e0982244c48920ee425c14a90da8087156c3bc80430dee56d229dd60305cd010e3bd8043059a0ba43fc43f7800a14ec1fb85832c49162e86a90c709463b3a250d0d521ae12848634583866600122aec1ef1d1114ee41b8004889f3b348f28d8529ad0fe632c85fb0e2614f423a87790ef61efc39c828685ff55a411f41e99f223bec0f48fbc8527488c03c85b8834f59d400d81a683a70b9c36882e0839f156c32f40bd806a0d4c05e41bd857a0fe20d5c901111a12fa097c4ad09423baa086c7a30db102762f8819c805b3014b708d1e801f0fcc04e4005800a00b40078005075a074a007c44f001d02764bc81ab12f9003e0978005001e065c0868e0f01c1003e002812f001e17fc0e785ff0772027487e412f800a04bc0568292825f003c002812f0bf61c4c32c87450a7a11d40de84dd009a0bfa097c12f000914be26e804d09c9137e29896a488df1de43bb8709050d113e002800f255a383c138832b0576199432c805f0e8a0c043209541005a1f2423e830524e214bc2d282ac83b31bb4975402d9c1e17c42ff85fb0d9a1a1436d870908fa04bc812904f20621aec245870724c200b20e9c44f1c1e07640e9444f8f4a1c3440143c3863e55120ecc7c90601074e3fe88010f4a1c24180409d8e2606f40ec8713037a02720e7ce0f07f6196434286b30e7211f4ada81cf03a648c485f87630ede53e21afc27b0e1e1ea2149ce0f0e8a03843428459015106f623a8745022f14f496a8116825f02a43a241258ab6170c040925c81c302b4180403186463492014cc9917fa579463d4005800a17c42ad800f289200c2002c00f000a038409285ff025e11d429e871309ca) (q (ReplayFast.packedGroup 6 0x4e844298b5f088e16c223ac7ad075a0cf420c930f1a3a07740eb82df05561632084c453166e02dc1878b5e80a30cac15d841907fe08a466682e3135e033c04383e5062604240284447835a33aa19bc005033234d401e9441088e1764336891f08ea2484445833707bb10641d6833d29f60fec11594ff04de4c3c0eb81dd035a022c0ff816527820dd43d383dd04f211ee3bf830c866f11ec2ec825d066d11ee1e58bf2866f14dc225833717cd11d64488b2721122d44236c3fb062b0eb418a4447807a114c23683cb166d0d662818e7e866f19b448e897508162074336891f22920fc440786691242222c49188af01160c8425f83a510e20d6417e82b686631ce43bc41998662074c1988005066e5a34a208401088e114c2a2833501aa0ffcb48814b047e066403d4447986e151419a844701aa0ffc33285e300ce326c31f84699be2091c0c4846904d61dfc9e1446981f6025c0a4444781aa0ffc19a8545081a318433690e52d362474490872901b6222c29492df029201dc123808502ca08141cf91c3003d0cde19b8cd886df03ec2234331800a0cc41b7817d04ba11b21b7c17d04ba0cbc23a8d21123a247c23491a906dd11d6a208ca9186e46a41204331800a0cc4b468d3508db30146008bd908a710346bb4331800a5a341984369875a0da2200cc3b18ca114c654433181e211b423a8d21123e224423490891aee114c2008c650662316a23acd35195111b62368d21123a247c8a28cd708d3224469a8469097911b6236866f0cda14c429985cf08ea30dc6308c9b048221248a2897508ae0cd4ae2945f27ea3fcc0f880db0e523a6425d852888eb103c19b883727020ec41e4855712f211c43d68dd71036102c611447190020e5c1ca8709297911b648f8891211234d463f8469866a0eb42e444558a8a5602229c4091aed0dfe14e83e306fd095622088b9288d07ce1f58649080a07cc33680d904aa50b2226c3ad074e4052208c71f13090cb6389826482fb20dc196841102fa5052223c0970299001600283f683a70cbc20b822907fe0aec06a917303a61304143827122b1108600080868783590438f89e8871f105c197822907fe0aec06a838f0982074c6c8437f875a003a0f9c3eb06fe2a94688888f03e634121bfd13307d62a940fc8d1086df2244602908922f60fec6414005800a0cbc08087410a8a05340a5836f283a011c053435f882e0d7a1b7c1010add09061f9824086bf0aeca0a40278bba009a1abc3f91c1e1b3423787390d09004e29e8012800b34d400243279a823f843b78fee860714fcadd42f78e4e5202174cdf71ece0bdc7b14283978e11445e640a592ea451432c90d32b8a375c31780a484ab07ac6a7422f8a6e5bda05ec77f0179045e0c685e881df0e8c1e040c986de1b1a05bc5d5141102861fb803c80f312ec2e5405982260fda021c3eb1c0100562028d80801f0fec1174005800a14cc007807901420fdc12a80b700b203240218c1f002a03bc5f440438be2010c0ce88c704b1010e2f8855b0a660cd41418bdb087218fc02180d5059a1f4c08b42838aae09de4648258819317c42998cc91b7e1eb448e891f087206742ab8bda80b3001400780790142095405b853307ee504409f85310b3a016460f8c670196177c8a490e50a56332202cc5330a6203242ef805901960fb46ed85572a6a5984603871f09fe0cd406a82e5235e0c7c79840c98b2236fa05bd411027e14cc32c859d188654f406485f10872497460681ad016d0326a088c430d420324a17942d0d9a11ea12ad4110a6604fc2988ba117262f1c113864901960fb46ed8557142654b4b308b8309ea0054460856b1781032662186a119161924064423d8e721f2423e90b6816f03bca1640a18bc20fda03cc0050a6e003c29884750bf602dc03c813f0e26385c26e852f236a1b5c34e86cf047a0284324825504ee14dc18180ef10ca5b7a12ad42f159a50b2050c5fb08ea55d470b8713027e0284323859312fa25fc46288d11b8e096461040a19682312404b85df238a028211ec5fb1c2e04fc298823d0c92095413bc593099625f406d969e84ab19241138ba9179a0fb418f890d1a2a4efc91c824f919213d42b588c0847b04fc5c68b9b0c8e164c18f94d312fd04fe2018407080a309a09cc0d3029d04962018407169d045e9b382e481df0fb42ab8aa51a2222740f9913081c30fac06c40c987460fa406c400f8192001400785310a6630cc62e8bb70812504464f80cb0aae2ff400a89ad0b0a1b34a2c847b2859032e3248979113a247c6eb93f52b8a517c33687ad0e5206b406d823c8193001400785370a662edc5ae8421193e460c299853716ba03fc0708bfd019603242c240e18a6614dc5ae8421193e191c07f85310aae25e448f8335103a371c39482e91931028619a8488801f001429b85fb1c2e11d4aba80050a621c4c26e85b90d3a1ad4996800f01c203bc03c85fb1c2e11d4aba8713022e02842ef96f1194a025c6b391c5027247c2050c5fb08ea12142ce80a0822f17ec70b9423183a30ec61a840b1b8e472c2c940ef8a6201e42fd8475177e045c5c887132aea385c6b380ef0a5e04d430f8563125d045e29b8b14801f11d424280050a62167400785fb01c201e4a1187132aea385c26e85b90d6a02842ef8ca518be2ffc205837d0aae25e2050d0292d7a) (ReplayFast.packedGroup 6 0x1ddc39493f501d225fa037c06f131e5a345cd406fa74a0a142028835066a15344c78ba9063e06641cf83a1176a0fec19e94fb00de1aac14dc2b508dd01be41a826f00de18046d7406f84de0cf4037870903f60a663cf94b12782571c7b4406f906a01bc3bc4199931e0fb421288c91122347c89986c5017e05945e695e5176a0fec19e83ad06ea4cb40cc4285931e2e2a13dc407111e224422b950a84f3150436292350d462f1c14180a90a6a023c77542558bee4e2a126d1b1238e1dea0ffcd3503fe09740ff93e117a6105c5de8b9905760cac1bf83ed176658d446383a11a2107fe5d381ff177a52645e9824d176601ec3c7831f2db509365de949917a65a3458e8323022a5b6c5c48799061e2f2a0ffcb99177a2e9c201945117a6193c2718b1d0a8a07fc5d983ad063e2434463914512ea007ca2f881d0473520c11ac0db1add07fe5de8b9928a22f4c2718b1d0a8a0cd46ed96610e3e100c1a493c9179608d45c4811d03fe115c46342358a8a0cd41ff80d5023637c431f824705ca0b9c0c483d907a61dfc07d814900e6330c4e9839d07261f743bd4211aa2a4f5a0ffc3eb1ffa3fdc215850311922244b8041dd8a8603fc0a5419fa21a449c2518efc833342d485c85011e5d05b60a984b482cf5a345c6412591a25b4208ec4072c524fd41f683af085622748604111863e44ea06fc82b01bd00861d6833d0456008408882bf29f61e7c16c410993a60b9207ec3a307d2109207cc84d1a0252fc4ff40f3a6ee0ec4b0c40df867a106c3e394eb243a0eb441187310e6e0474309847081a303e40cf80f30536131c13583c901a20c2416f93aa81931e64846407b87f608ac20c83ad067a4f04ae3837729fe53ec064826f00f501be20e87fa80a31cdc0fd402d8a8a05a2010c22b02220eb4a5b880507f60c3415e841b067a08aca7f827b04f20a6416f946d004233da008d451005a00440028108802301bc008802d000a037c32285d90cda2474494914511a23c2c02880fd168209641eb8b4e81fb08a4092829d01f9049606a83ff2aa60d9c11f80f90c46061c23d40fd84b2309a028c0df0c8a1764336891d228a3c2c48f914901fa074c5a08b5b07d2014440840fd81be19142ec866d123a4514785892911a203f45ad8125161503f607e8b0b08065a440778c7281fb5a3461840df800e03540b680df02ce32549c28cbb1b8e24a4468825903a631da06fc0df097203f41c7416dad1a03c20b3cb0b119e23141f483a301b2371c33785e3197614c408d8cb480df00b4002806f0213044c29b803d02123582037c005005a004403781670c8a1764336891d228a3c2c0b6891f22920cf40cc8b3117c62fc41948a8d07da204438f89ae833319142ec866d08da247a0b6c5910cd9059e19e8007182e07cc626816718ee2a3407e8ae082cf0cf41fd83ad1ba609da037c06f02ce19142ec866d123e22440b68199065224748a28f0b03ba1d0416a41dd97c64224618419996b64224598416d98b642245f84167833231dc12e84b880df100c0cc86450bb219b448e891f12522314448914911a22c2c5fd8aa3044a0fac89982392ad610a4215816702da07d40f580c12a5a2044390872309fa24ec2aa879b129a0b1c42c8445078a11ac14282f100dd066664a8cfd182d004601680111a32042649488d1010f0e9ca0c4083908e10d203dc2351e590046008802d080e191c00280830bb201ea041c0070c8e020c1d3868f118e23244678975118a33cc6df8dc70f5a173c2f1808701aa074c9c28c6e810f0cd41d685c918120cb46074083866a0e9c18f9368802300b41f6802d00220014089803d0bb2021a028c71f00a100460168005002217642038d5e80f70fb40414011800e0424299853100f6004464383ed010e177c646811b8c7e03541ff833508d10046084807b0c8e0e8c1f486df2c8223243949149080e035419a83e9074614c400895350e3e13fc3ba877705ca1fcc8fe8f348213191ca7a866f24ce1b9448f89292292234436f8a9307da204408d880e80f70bb403d85330a62191c0cc833502110666176807b080e2fdc2ab88c90df5042620383a319fa5904604872908220042043c4071ab9020e1d380d880f70bb432394f50cde499c48f89290dca22448a488d10dbe2fdc54991332ad608e495392ef02ce13f439087230efa0952016c005033234d401e85d9288201ec5b285370cd62484445891f112200b41148083053a0f742004083a882176429b866b123e452448e914519060fc4408871f01060ffc66680cf065626bc15d82e3082e01440438c3b049a0c4a041c0b7194a0c3c200407b800a066469a9441066e01ec002803d02120ffc11484530bb20eb419e8d1d29f6020c20c94ff04de3cb40ee81d70efe0d4c186862306cd020e114829d1a32248c4368537183a102c872872907fe022c190838d0da602fc06d82fd047e0d9c0de832705d6020c7b2407b800a00f40848d191242222c03d83ff045210640ff82bb065601442608727050e09c4a9c41ff800a00f40848d191242222c03d830f08323464490888b0a6e0ffc002803d0bb219848a691d52aaa04140d681d704220d4c11f8165236e01240ff808d0b0a14f481e90990eca03d203dc3ff007a114c2ec8c2900f618fc2178165097d04262298b3702122d441eb8b450816198423a881b12f6))))) (q (q (q (ReplayFast.packedGroup 6 0xf5e1e280bb00222e7a1e2d68d2afe0f121ddc413106e0eeca8283c92a950f161e280bb07ae00444198baa87af02ec1e283d7076202ec1e283d7106e47340088b13176a0f2c5bf43d780222eaa1e2d499078905fe1dc817e878b55fcb4683c501760fd40088b81177e102c3238b150cca001429b8475103625f446293a100ce19a21e2d68d017600441e283cb07ea2c521e2c01107ea2efa1e0c5d90ba22f321dbc01117390ebe1d785d90bbe31ba1d7cba30ba22e920bfc3fb1aae05fc1e88ec8872719141c7c31f07130fac4c18d150a06476a05dd68d01750dd632393bf1a2a26cc313878f0d7e231c29c8975103a33cc38a87ad0dca1df439794ab128229ac21f436f8f8257f21b0c91f099a47621abc3fb066f1e9c9c340bbaafe0044a4c80bb173a2c445d483571a3102ee19b8b1301760d5e48f91492a5a1e3c03d40bb8cca0f9c05d952116320ce63d3807a866f100ca4c832328d2233c46283371a322ed219bc66507ce02ec29b91dc866310142cc432d8a965702194c54b06c10c9e30483b3043d0c4e20c8388860704bc181430d87924192097c30d025e067a186c49b094e12a477743099dfa5afc24a8ef286073f8c77d42fd8102079217ac15b24190b6e99680f485b3027ca3842d592f2227454a42c7865e1d0453442b9868606149d542b78be60672151d5931a910a662a28330850b0ecc14240938766024a142c339269505de0a9817700710a0e327961c802f05fc04d801684eb027ca714201840210a20e5c0fb0069071629f8d1682ff355c49383d3038a072c16d82632785024e0ea9542802f249c07f81c50396098c0a24003863e0fac3278407085609ec46388c9119a5c04899914512ea22bc06080c72b8a09449fa8dd702a60194001872d0e560bec17e817f002e216c45a87850882211c13a83a105720adc382809284d31824a0b81910e060872133c60919d108ce04a8034832714fc1b741838306064c01a41ff857a4f0a0efc5fd0605066613382691179059e41a816682d7211c00b41678bee4f3a0a5d53509ee4ef2037c709050e14ea009cd3503fe004c037814b139e01bc5df832b06be2c540b38b81116248d444791450a82517c06d844e82cf105c195835f079a0aec1ff84c1106a0cac2a0874108dd052e12e8b9081c70e845bf408987f60a8a037c32b139e150412e874106be20d49e787770ef21c7c3fb806f2cc2259cafa84071a2a0c94587406f8a8220d491a86c5049a2c7c14183251fe5010638687270ef5004e0ff806f173e01040a58b91106a2c542a0858717020314458889510da004c5db8535064250ca009cb15106a052c5c885410b0e2e04458888f12ea03145058bbf08161c4c009803d0c96022452f877b0e521c7c40f84d72621022641a85410b0e2e04458888f044a282c5df864b0d8a2ee42a888f509da13ac389889311fe22544368975018a102c4ef831d02ce4c4438f872309ea13e43b883b7026615fc39480e3011205ac40f817f0f621ebc22041678d8a2ee43c7879900f62eaa0a5c835162a15040b486c5246a2efc5dc8bb70c9e14d4228814b049a0c84863414b863a0a12020c54d066a01045c8938b246a03fc3d089270296011c92c4041973e153419a93a5131e2efc41a864f08161b145dc8167176e093422881df12f22274ae2945f035a01043bb877b0e521ce4386881f06021eb40cc85f70a2906665db86c517724e945c083350a9a2eec2a885d3046609e43fb8bab07f60662020c299177617dc02082cd0de10a665c085510ba609e45d583ad053109e63cc86368467036c9d790c925a60bd44a590a083bf2e7c2a68335274a2e044c78bbf0d8a2ee42058167176e114441a824d0c9e08944488d1f2bca2eac1ab8bbb0aa2230427b901882cf1b145dc88350c9e4e945c083350a9a182c1fc81df0e2634b45dd871f0e4e1ca415a855125fe059c4bc889d103e57143d685a715420eb43c786371755059e5dc83f3044a22448a488c11a3e457caf2881309ee13ec0b2857517561e3c88583fb06825ad2074c3f319b501be0ff806f01d2101c0b38233171a2c4419281c1027a2df2119c0e902ce08cc191827913665b6c08a88c90f1e452441a85410d8a161c5c293c900f62dfa13cc835022a2dec1ff85410d8a48d45ca86a31aca2e4a119c407106a2c3c1f6831f121a4efc68a88c9112245242a086c50b0e2c6458693c9226608cc2ab8b130aea443c895860b0d99059e0b384e304f10a160478a3084f3101c41a8ddb063e24349df88c711921e3c3629235279e45144ba88fd16322c5c2e785f72b8a375c22893c9007a16a42bd8b1302ca0da2074c27901d209e416382d90a820c8c20188350b0e0fb46918b8b018a546444888c9084a0e845da807b0f1e1e943cf841d26220c0438f87090ee109e616a8541058e20d413c82850d1254642fb888f2bda00f213cc2c707fe05a413c42d9931e2e6a16ac98f17510b1e4c78b1e82cf275c26a8b1081d32ea45058b8c80df07fc19a806f01d2059c41a831f200903a63278835274a0cd42a680e916fa0b1c1cf83a1173a0fec18a829912f256bc3bb42c787da101c1e0843281d320d419a854d01d10a6619e94fb07f61c9413782992bf6066214cc33d29f61c94137883508de251c3a6839925d6228440095410c1649620ccc33d053103a66ed96610e3e) (q (ReplayFast.packedGroup 6 0x2fea23dc181039703340e54475880a192411383e92d4a427c33782f1123e24a445a914911a254b41a68d1083270b640c98262832f0ee42e885d717fe065c5fe43378ba20cda02cc00500b111b620b940a823714fc08d40df931e037a097c5cf025d0b1600082c48803101420042838c920a0a0ffc00d18b1007e1a4801e82d30d240b440cd819a07fa008c1e70021082e195820a88d7100c5094045a552011217fc3ff05fd11a629b94371161119604c91510069115629b9436889f17045ed444582f2099a196c713065911062ff81d50f9a286457c94312a464f7c35740d98c8e036221fc405044e54842a885d1123a23d4509942f21ca3324a1684eb09da01943728868887b0f044634269876609a221ac64516ba175c33640cb993231ec06593c888271c4c96e40d9880e0362208cca52c5e320a158c649056219bc204891f11220fd2200c40d081231921fac00d2bca317a15cc1c705710dee29b837a87bb25e444e891f077a19b217cd6a5213e0be49334039881a066401c43c38766074410f42a387d600542d382a2878345144ba83bd8d6257121ddc08504410ede0bc83a11989088e30381cd076650fc15c81050216088a1d4c53716610dee21e866e855357ac37e4257944e2d1a0c2c257030a087209dc13b07660aa21baca992a410d86201840717e10aa620c82a886ab510c01e42a9839a0884aa5809b06861c02133c5d10cf9065e0cb82668017002c18a4155a28a089c128819902a905de20283f30c92089c336942f285a247c448874902ee0552119d24f235a08cc6eb4039ab8a00e4a2f4125824a24a214ac2a9052a3b9a154c2a92bbe41f2154c2a9077a424219bd5210aa24afa167c349003e0996195837e849f2e5c2eb8b92810745241f992a725de1d2445e86bf0e2a020a0efc493223d062e0f5855c82ff012c99d411185d608fa00fd53f003e00440b4800d049e04443d3817f07da0ea40ef85d7075a4e841fd93c102ca062c1328ddb04f659846e4871f161a2e0c19a819304c612ca132c40307862e2a088c17f03be173c2e885d707822f046ed83ad0e2654b43c787ff0f5a0442127c00d003e100c00881690c8a02ec0bf8b9b049e2e549d0838f16f5093e2e8831f2db1007e006801101762e4420489df02d219142ce8665003e173c2e885d700ce2edc38980df177e09949d087ad1702206c92791ad07e608ceabe8154803f102432286650cda5164405891d01b62c542a283ad01be2efc4d1801f0e5256020efc31f1d5d05a60b481df1a0e00f20efc169000a25241fb40cba292032a0b6c09b046505a600680bb02da00f40ef82cf02d2093c19a83b90c92100c1c7831f0a8a2b7475785330b9e0f5c604424f9b7205a63248403002205a45c383890482115c0168bd082d31924113840307da03542a28169270a2f4418f8bc914265b6c84f89b3049e3452167c337077236e41678bde866f00445cb42cf87f60cd416788c921cd077e61b80590c920ee401e854503be30041fd8335059e247c336866f0b9e14cc1eb8c9a83bf36e401e416d8d5e00120a2c3f30c925164a16866d231e0552070c3fb07da247c4948465059d0376070839f06c101660088bba801b03740068d3518a1003605d80dd18361924530800d03ce101402c816d022605145f283eb048245144ba913104a20edc62a8155062e224462d891f1bae169c336416d8176037460d837b1685016605d80dd183619240068c57014217fc0a28be50482451489881ad02da02ec06e8c1b0c921014050814517ca315c120914504a2036c89881ad00b229840ef8c5302ee08da0efc1df0019051605d80dd1836003406a8217066a05140a780db09bd05b662a8db5033a316a06ec00d272200341dc80bb07f603e406e813f066e0dd41dd8db9066a1abc19e835518e62fac637816d059e25e444e8dd70b4e44c21ddc37507f60eec19e835517d604645a443bb87f6063c9d08d7f16921e3c029952c86eb19241fd83b906ea36e419a83bb02da0b3c2e785d10bba247c33785310d5e31a41ebc09f078b1c4c2d943bb87722fc43578bed0ba25484a1790e5123a036c3948455003d0dd61f683b901421744a90833d02da48e448f91492a5a1e3c8c0832516450cde07c80bb001a037409f83fb184e0dd419b8c2086eb191c1dc83751b722f541b085d10d5e308a1bac3b916665aa41ba40dd87f63074a1180dd066e317a06ec3fb01ba36e45f38315123e54843578c6081bb3194206822714ca0fec1dc8b4501421744a9085511aa24394a169459123e24ec19e87af0f621c5c0db81b501ba23f418a8be72302055e3c781570af10d861f683fb06c219b207cc82b01f10edea908177880a192448e891f228a2244898825102ee44ca194c713065105de0bb9700875f14cc60f416d87f60fb420286490cda48e407085c7123d0556032816d22bd00361db953f017600445cf8b8d0c9205545be817f001a00145d28241228a25d489885a70b0505fe33280de82ab02ec0088b9f02aa00361f68b8d0c9210144eb86650cda50bc91c891d123e25d48a496612a5a1afc06f8ba90b0643943be86e50e2a10fc0064155800a4e841d740df90564bb406f40bb81760f141eb815502fe0f720aac0bb078a0f5c0aa83bb18a105561fa8b45293231940aa83cb17cd0f766a98c5087af0f141eb83f5076d) (ReplayFast.packedGroup 6 0x9e2056c21701aa0ffc262814708f608fa02cc32f0a8a0b1c08087410a5207144a540059a6a5144002402d878257d41cf80d8800b0d7c00482cf005a001400880ad00b22f445d48bbf176a0dd423a8bcd0a66046c5e3405980120044056802d08020b3c078805917562e7c1ba8bb90c7e002400880051be2046c0cd8bb7031214cc0e58155239d03c6056802d080200241678005002203c40b58bb11bb611d49e485331792046c5e1416b805a100405680f1001200441678649022605ac1f682f9087e14cc5d7811b175905ae0168401015a0474078c009002200b4002800d13ae2e941ba81bb17460c742a2863f001203540cd8df10312033408d81cb029209ac5d080770a6635cc29440ad805a00242008649002202b45d48bbf071e2e2a056c02d0012192400880f100b22e7c5c08335048215141e084570cda02b47fb40f1801200b407882cf000a00445d28b8705da09ea078c009059e00b4324801101e205ac5bf83eb04820f04235416b8012004401680f1023b0fc423583c1118e009a078c649001a03c45be84511b6500b669a80092d1a00440168b8d03a60472016d68d001200440b5802d173505ae00480112d1a0b3c5c78005172e04741ba8b9501aa0ffc08d863f1be2091c1278b930312268c29981cb02a9047600480112d1a2e4408e835f17190476004801116f600145cb8403072503c649488d1123e0fc45cf8b7d05522ea2004c9490011038610e8221012a09b2004c35f001100fe006962f18bd0026004809f0e260ca423b8479238a00fa065d14512ea048ca2f823927e900fe1d9817a801300fc004811d019603842ce8169005a1042070c11d007e00240bb80cb023a0024070803f0c9219bc48f83b3066a00b42e484108197047401f800901c203c42ce85ff02d205ac2988533019505ae32c840d0c9219bc15891cf123a036c3948e070a8a163a078c0e10c9200240b5853101e209020bbc5330aae326c6a28c9881e30ecc078416b81c2103408e803f0c92002433782b1239e247c06d889107ea055639483350a8a3a1c174411d823a00fc070864900120cd40168c9f0a6619bc48f88912292592c1c88dc8823b002407085450c920ecc560824101e310348a28975024609449fa894b046900fe1af803e81bb10142eb8a2704b6051201fc03f01c102be235843d023900fe01f8531066a03c4057809f0c220f12057c0af005a00fc00481550a66101432482310cee32c40b485d101b90556004803f015e055400683b70a66319a057c03f0a620cd4078860907ae00b419a803f0012044c0578155138e10141f58649044a14cc64584950712090444e88c904a24384178834b1179055600483eb047502be057853318d902be299800d080a19240f3849502ee58a4560889d0cda0ef4634403f880a00241f58649044a079c08996a515e619bc48e891f228a22448a491312e0244cc0328153007e02bc0bb82f108ea4bbc0aa8199117a1e440b54177923e2244899891d228a44c48a4840507d6192416c92ef02ee15d40aa4177880a0b640bb40f1880a00241f58649073e5a74a0d848281c30cd41af801701c230740048545005a30eca11840b01e230d411b8c2902d20ee42e885c923ed08de0bc93c904ce259c4b88c3712ea23142ff837d046e30ca078c01701c230740168c3b0816508c004824112ea206c3d682af138e03c461442af813e0cb4194845908ee0d82078c017005a508c61d8545019a002461985330cde0d24304840b07e6089448e891f12ea452440e92ef254e1ca43c7871f00c61dd438695ff08c63f2c157834f027103860708009002e00b407886450c8e0e040b4962f186103c600b802d027e00241f580f1013e0cb43898329265a11dc23c964b238a23242148519085503c609f823101e2003416183af02d20adc2eb85d118790ebe299862a81e308c422785330909038600b802d01c22b0407840e18012005c016813f01c2033433783af013e0cb4194845b08f20ae401a43af827e0fac24a89c7119210a421583af09420d342998c2a869b0fac112834b02720d32250c53318850d3644789672bd244ca1a5c34b069a537a070c609123e0b64070849518621c4c2ab93e2892b22448a4964b22660e4697791af02ca1e3c1c84485827e0fac112866f2c72247448f89291122234489995e508523084624834b027109ee17c823b84f6376c11d44518782090216cc3ef123e589c49442b788060372119c3f30465002619a8009032f085cb4c413988163422092c3ab001d009e1f4831f12d1002601683350a8a002404f832d038a0b640c986110e2613942918775057251ca004c35f0a8a0cd400b8949090a191c0928bfd0a66009c8d780090e1a388409c846280130ecc004402792922ff42998545019a0cd40cb8bf3004e2ffc15b87090e1a1bbc1b0d5fd06010ade30483b300120adc04a809b04da4bec2cb42b7825e3b42157c60921b212842c587e5012a09b41c8419792922ff4299835f0a8a0cd40b483b9138e065c5ff866908a2248c86390eb11d20aba092c949066a005c1af84850a8a0d840928be917b60fb46ed846b05f20c7cb30953509fe10ac78c8ff3118e034c23083c1056e3022092c6470a660494299831f1fed04960068bd507420492242cc0517e230345f183ed063e14cc84f4125824a19ba23ec3a106fe))) (q (ReplayFast.packedGroup 6 0x4141cb8399055609b41e483d9064e4b44b11804b29b6200204cc0090142003405d837507e200fc205864701322cac1208389044a58a409c881b08320734142409980120284593844516bd020e2b2800d0046020c089803f0c8e02ec1fb803d06ea0c3c00f8bb881070014050800d0046001405d8375061e2c6201fc011001a02ec01f800507ee00f4322808300a6026400fc537003d026600680bb007e514400283f7007a1914041805308060e3c598408392160032029d451000a014c5b2406ba8a200141fb803d0c8a04a42348c1280b7514400283f717162c7c11c837a80a751440028c052dc211542a4403f801a00fc8d180bb28a200141fb8b1f047214dc00f85eb177d00fe00680bb28a200141fb803d0c8a0dd45e68b730a6e007c2a98ca4803f100c1b8400d800a007c01f800d00222e32006c03f003e2ccca288c27001a014c2258bd480a7007c01f800d01420dd46108b3328a2309c7168629183900fe01f805300b634d41e5833b04b5016e00f803f00a6102c0508b210c8a34d459b96a90711014e0508645007e007ca288b4108d22f8a01fc01f007e014c02d80111a3224a446894691a6a2e4202dc053007e007c02d860907fe08d405f8191081614dc68c91cf124621b41c682b9010a02ba02dc0a10c8e016ca90892911a251a49c89521123e45241ba85d10aa20ffc61483b3031e4f043c7880f101a0cdc1df8ac680b7346449488d128d234d461a4053803e514402980111735014e01f801f28a202840298c491c5a30ec29b813f06464772029c0a1007e007ca28952112522344a349391187500fe00f8251003e00fc8d18b3a807f02841ff952106ea247c59a9149031e0ee49c893c103862cda00fc01f00a600fc02d80a105520034a288bf10e662ea202dc06b007f014c00f803f28a2016c0068b23169e2c440419089007a0274447405b803e014c01f827b014215a4229805b1619014e00f80a100a602c4006811d081a026208ec64901cf51442348bf0816301ac029c0a1003e00fc324945100a600345918b4f016257ac30483b31a6a2d1406ec2a3201902c632483dc80a700fc00f80530142079c2b480dd07e202c402d8b290bae34d4235825a81bb02840f3856901ba016e1f984090c92089c120819900b503761ab8b24816300fc00f80530ad214f41f8871301421924058866d0782231c1208d35004e096a058c4090142079c3248227123a0ed41e08199106e11ac12d805b87e610243248227048245144ba83c12b8a517c40e881b1b66016c0a281b701ce1cb439587af123e1c8c135843a80a751442048b310c9234d41c78b64803f00fc00f805301ba0284058800d0c9251445d485d9036619b4490888b054103760298011162102c6206800d0133026468c4083a8a22d3c2298b1080a7003432494511c5a02842008053010633e404cc3f10c92089c48e891f12ea0f040cc9149103a206c02d880f0f621ebc38a87970885020ea288e2d001a31941f886dd1ad1014e1ff86090c7e064412380cf01421924a288b4f07660ae41a983c3013201d45a381230bae36da00fc0a11a6a00fc0088053003e093c13d84e3023a2c4a029c06b00a6020c05883ed081211ac1e085d7118e5b1421540b187fe08d40678609032218fc3898ddb07da4f8c407846b0a621e3c1e08595118e157c37e835301320e7c10f80812a3d02be1e1835281070ffc11a80cf0c1206441d982b906a60f0c04c8075086a048c48e4053a8a22d94029835716b5014e1ff8235019e18240c8945108ea08bc15c835301320f0a01fc053010602bc0588beb023234d401f40b1814200342228266815f01ac041c053010600345a4962f1645020e02980b101060ac459589b103ce02841d98d3516be02bc06e8ddb2a5a08cc5b3878f2b79020e02980b1081a089c05095210ba2247448f892928b250b486290e508ae23440da87b10f5e0bec1ba890d010634d459340b1a8a204a45b98b3107f605a4a908315123d014e058801107ee00f4035800d04e64e440068157081a0abc5378c5f0a6e014cb30952d239e350c39187210f261b9422142af86ea00320abd45100d600341ba8c7281630fdc01e82af02ae0ac49c880b085630fdc01e8011003e2c641ba8b1282af00341ba8b4881630fdc01e840d0c92089c0588b5f1bb60fb4b30952d05f20ecc235878f0a6613d41e08b67118e52ac21587ad05aa2b2492740b187fe0fdc01e840d0c92089ca9085510ba2247448f893b28b250b486290e508ae23f48a480b10e2e01940da87b10f5e0ac40c78eaf134a055c6bf42b19d5e1c42157c3f7007a514413d8b7306ea54841ff8b5b123e063c8a489931afe070c5b242a9802200342258b7c84f70044a288ba900d62c7a13cc3e9006109ce1ba8ba284d722441f792f10e921202133c00d06ea2faa057c3f1015d096e5ec806b164d09460088b0e849f00445c88b1500d62e7a11dc6bd16bd045e1678b128047093c0c081170476008c1a9424f898a0acc1e883ff047e0d74217423b8cc206340c08117055616da11cc6450c8e2f4211bc05f007908d631f967e838b1e3c988417787de0d2413991fd29ba05da0ddc32b22fd06261f483a1254905eea7587310f860ecc3e3841b27c221e4238870d0b7905de1ad92f082d70f2441041558b9e283a08dc741058e040474340f18aa2) (q (ReplayFast.packedGroup 6 0x12ac1b2408987fe1dfc1a982e080a7014c008803d01120cac16684c50bfe041c04787dd0fc2590a047c011007a07242d68221055a00d403b87410d150226008803d00a6131408391ed03920b7401a4053802200f43e68011007a17fc059805305260d9c0ea86f080a7004401e84c50bfe0ffc0de81c92abe50c4378842f08fe014a02dc00501ca29cc2698c7880a706340c080bc803f1f041304011810610dc0028011003e07fc5a6803f800a0a0200fc5652afe0014008801f07fa063c6bf878f007e0a040028b3f16c637a45bc403f87fa063c1d988ab04520e6c16593f0803f00145ac8c2f19020c8c57f9460802355fc9f291a3000a007c00894c7188e309459f879906460e8467d401fa3460fc4008801f007e00341798405044e0c9421588c7119206648a493c909a631ca01fc0050022007c211803f18e21e64a288c792aca5b6a01fc011003e19341f88d78803f10dc002801116e22d349e480b112e500469f28565000a30e45b1800518c6559400283ff0486328c3cc8551081203943268227002208fc0b2801f10d6227412981ad00a600fc01688f711ea23fc4b3857f0a0a107a016c79909f613f4016403f876600fc1dd812c80a71e6402988f711ea23fc4b3857f09fe107a029c79909ea13cc016c2a7083d007e3cc88fd229223042bf84f9083d004600881c703a20d4a008c0050766033c05f83ff0486328c262801110d600b40c0803f04421194042801e807f00143088c9d0a6a023c096402d800a086410e80850c22007eaa3812c80231e6447e91491182107c27c857f25b615e2006c64d1af10026195801f07c60492002c00504ca0032002c005002200b41e5800900b50046004803f28a200445da402d80a60026006899f011202641e5808900121914120803f013202245a8840707e60024322800d06560aec4ba93d71bbe1eb43948417076600b423683192d02038c59a40998112003401f945116b6320c08c825d18610226006899f007e0224592945117f6179c5f9405b807e004408b4053807e02240088b7e807f001402d8053007e173c1fb803d0bae0264225805300b600fc2e783f7007a175c04c8647001a09041e0825d04a102660088089161a2e0c29b871327c634d45c0405b80b6014e04c8053089600344cf803f0132014c00485d70c8a003405082410782097459c40a1801a0cac01f809900a60fbc11280090c8a173c38980a1080e2bd49f1962910361ca4298859f0eea1c7c0a586d4814300fc00480530132003432282410782097459b40538132014c004864508d1014e0048099001a267c3228241228a0224029800d0656191415d945104ba1d045a0828d28b9026601f800d133e173c00485d7013202841f880890156136c5fe40ab8e260034195853d25ba1c7c2df8810814302240068b290142267c59340a18e260034195840727c614c496e83a11b95026604480090c8a0034a288b31181a0ea41f8866f0656247c494914911a2203c3c7942901b2301202dc0890022016a01cd145007100fe002803e80d718240bb8fcc807f00fc055800c807f0284323803f00d619b42b686470cda247c448908907962c52035c03f0142026401f808900222e0201fc06b01ce028401f8d590175038e081820a817701ac05086090766003432380890cda247419595f517b207340ca8184807f028404483f1007e2c9a050c0e3021602ec05094510e6636cc5df891f125257ac46894188177514458f8b6501761ccc1aa410b80d6038c073c0091b66247c1d986092bd64032071c08928a2038c5c5945101123014598800d01420cac690892911a20362071d45101123014598800d00121914336892911a20cac06cc089001a514423e94188177514458f81f3168102661f4808901b20e8c071406b87ee00f4035809907d200fa04cc3f7007a1914336891f112201ac05d9391013102ee1fb803d002202241ba8b8508962c6204cc3f7007a01ac044823b06ea042a035c08906ea01aa041c3ff0452020a037c2bb082e1304138806e81130ffc114800d0107041c3a0806f86560aec20b84c103760a2c210828705c500fe1d080d8803f0cac044400980120282006c011010601bc00f800d007e02649c882a8813300fc32280e6807f00fc006c64501320474073800d0176112c037801f055200345f385370c1253d49f1943f0f5a4b4405740e780de007c073411d801a001404c806f003e02eca288b4516462c445a7840704460b6412b409980de007c00680bb2afe2df4b178ba281070014050406f80220034011801f00de0c3c5d1406f800a02840068375017500fe0068d53003e55fc588401f802234d401f800d0176026400f861b04f1007e0418099003e00fc00680bb08962e0200fc099007e191c00680bb003e020c04c800d0176044c050803f06ea042c30483f108160d2429b8d191a86247c3d69149101e10640e683b319aa1e3c1cb87fd0ffe0f241ec876b00dd042e2258bfe815f07348ab4099810600fc00680bb01320fc42058647000a2c3458a8241071208941a68139198a0d4402140998012028401f840b0c8e003405d8099015e042c6df85d7023a58a440d87ad039a0ecc1cc948307420db208ec2231651042e49480b191a2009a057c099007e102c0048647001a2c9c304824112ea206c3d68419287e07341d982b90216) (ReplayFast.packedGroup 6 0xa4e1f98ae7084d0a16a0880dc83eb07540a583eb024507561f483ef0259073e06e80e501b103861fe8229067a106c1cd87d10b564bac1cb86f9050a52f2051c03f1436052a04dc32b2335006e0e78199003604b430e822101c2088401f814b0146063404d80bb0301028e8aa80a2839f006c110812d07e6187430f80e10be250440738d13111e381ca21818c81c300fc070401b80a6088400d81810c7e070c0cc80b7007e052a0e5c1cb03aa073c0fa8ef4851b01b4053428586164baa141c18f2a1a0512140c1ff0742040a13fcbfd180e3754606427b84f2040c20580e684f3101c20180d884eb375400940ab825e02ac1d1817684e702ac0bb821b1baa0302138c1ff0646052a136c17102ad09ae22e8e0284c3546409442458486088418f823481c3052c070812c843b0f1caec421980820a6a10bc16f107d084e1d081588423223cab5417399362ff4326817283eb07542488f0083bf3f2c765966b1d7d07560e581cf094e123c77b41cf895612a40ef41cb86125afc2568497223507262c482f4835306a43618a7f0a3d061e13f8dec828f554c1fd80d5047e061c0e58146838f0b4416982da828f051c1fd80cd1c7e08fc175807725a506ae202954483531b0c0d4849f090e3bda0d4ceef0926441a0d3c6211f5901ae2038d49008623243c7914900d6200a0cbc407042103a61f9822508563454464889101d2347c2a783de83071724464400b875a0cf4463800b119105ce0d987ba82c73dcc74d95dd2bc5047e2248e8d03ea3daa051c03f02960604051812d02de198420c91d5035a06a2051c03f029616740c0830f0386019c0b981ab0191026ea068a59081a040c9f080e6803734d4a08944301ce063400d812d018a347c4479145290e517c08180db0135006e69a9443007e052c0c6941101ce044c1ff80830206521c072889d2292028c06b8df1003608fc0e18f1100ae107c2828f488147510c0c6810301ca00fc0e783ff0cb21f340c0811302c6033c03e85cd298611fc0bb80a32446047a0b1c14b047e091431f81c3244a069c20f86f129863c4428293211e9103ee20c82df1ebd0386b1781c2817734d418b80e704422b040cc8011017655fc09683f3031a517ca2a889c8177036ca1f818d01ca040c04dc2bb082e0caca324095830a00fcb17818e808b25240228335032e009c2a28335012a0ecc066814d029e03ec1318183038e086204ac0cd02da026c10b8095013e01144a483b3066a151401383fb05de2a0c1bc8261083a11bc36581c7043901161d980cd0cb2075413a809302da0cfc19a804480c7018c0554045819a026c0e49299019a05b404d81c9042e038432080bb0ac6025418d80450426171416689af0c7214743bb87d90ee902ee066816d0ac6026c0e481630426171428685a5079e0f8405d89ae82c705042b1809b012a4ff40b183c901760b9a070c5f301c1099e1e48d7484cb0fb49db426186820ee4a2d425b8c9a06cc20a425787a658340164005800a531a129c0052c61004e002801284a300141b5424f800a5a2a123c0052cdd090e002956484830014abb423b800a2e6211cc005138108d60028b4c84670014612422f800a2e9a111c00514e508860028b62843f0014576421b800a32ba105c00516e107ce0028c4683a300145e541c3800a328a0dec00518e106ee0028cbc836f001465941b5800a312a0cfc005182906660028ca6832b001465f4193800a31020c8c00517c1063e0028c2e831b001461c4185800a2cfa0c0c005177905de0028c9c82d300145ac4159800a2eca0abc005191d05560028c92829700146404145800a325a09fc00517a504e60028b88825f00145e2412d800a300a094c005183104960028c0a824700145fc411d800a304208cc005165d045e0028b1c821700145f74107800a31d2081c00518c5039e0028caa81c7001462740dd800a2de206cc00518f103060028cb6817b001456c40b3800a2daa055c005191102860028c6a805f1754017406f880e120a01dc71f0e4e00ec037406bab36086a032c3ed063e0e9cb08402d878e4612013c005002e300c653968d000a320461c8005019a15141d9864d004e328c30482b901c207440504027844a00b200bd451004e0cd400b800528025a2c2398005280259bc0f3811300ca01acb178c4715da0d7c0018c7080d7001460883a110de0c7c1af8bee80cb0014b3781e702262a6c5fc8c2f00060d7c0ff4063800a302cb178cae804f5004304802702760014b4583eb0c120cd40328c2f00b230941d0831f276e33ec1d982b90e3e1e3c0c980cd00c603840e8803480cb0cd414180ab01660e7c1f582250ad2438400a84330906010c46388c90182031c27e878f0f2645140cc88f511224524a2e81591b922684032846706a201ac2d08558816702f4002822503ce044c0598afb00b2000c63a40bd800a01641d08c79063e3fc2059c609016502ae002822503ce044c64b8a9b00b2000c0ff40278c1204ec00294011832101c60a864b17f20fa430483352cde2f841d980590a8a2fbc1d0831f004e4edc85d90b9118e13d405540bb82825832059c3a10c960372058c79902a9028601a809b066a0282055c97511ea167c6eb402d82f215449e4896712e223d444b802d26b90286131814e8133001464b93c91979023e181812f011e067c24f9110811f)))) (q (q (ReplayFast.packedGroup 6 0x22c41a83ad1dcd010e004840702a5005600a8017006e014c02a80398c1e0ecc41a83a100d5005601c804300aa004c00b80ef002a1b1461e401587d2002401b80170c9e35e400a808318cd010e67f80128073005c203813d00aa33f40094009806e005c1f6800900722c5c67f80ef00aa2d9c1ff8015009e2ce200ac4071616231c4ba83a30c9e142c6eb80ed002900e60048037002e014c02a962f0d8a2d9a004c017006e2d4c01c940500aa0fec1f6840708464de419e83ab1672374c00496c52a1500e601b8017162e059c01b8b5307f6005c01c8b390086013c02a404384560fec01b830522c60c5413b8b46807300dc01e8407002e35c40b1803900a900de01b8255002d00de00b938b002e180441a80370a9a010c02e80130c96005c2a683a7002e20d420383ed2c82405439487f70ef21dc418e814280bb101c00b8c3f178632b42c383a702f5010e0a88013006f500400bc05d006e108c059803f002e014c0978043061e09ca02ec0370166005c029812f00b6064a021c037002e09441f480531056017200bc017080e100c20280c10142367c0c9401780aa00dc128801719fa04ba00bc037016600fc00b81b70f9a497c0314017806e094402a80b3007e005c060864b00c601bc3c783a1008501be01b82512c522074394881b0f5a18241d980b30ffa1a543ff875d0e121c340fd8325285618840744017862e005c058821a806f011401b405d825e108c9768d2327c2037c0db8193014202ac0374037825e0fb402e8193006e337c0db4037806e5044060405d806e52640604037ad1a04bc0c981510326193c203812f07da02f40c58429002a065cb2088c7119206bc0d887290dca451405288912292517c06d80372cc2015438f833501aa0b942a2877500ba05220c5c3a7025d03b60d687ad01da00f20bdcdff00a9054e19281c082a30e9c1f696d1198e06dc01c805519fe002c6434039874e0fb41188cc7007200f2043c08700aa05ec0a893a119150546060808700aa05ec30081510aee310a0a8c153178e32d40a8850b193d05ee0a98bc7196a32c40bd80b7191505ee65a8153178e021c02a8cb102a2327c1f685510baa03041fe833d075a030c62182270c9a3c2c44e88fd229223040bd816506f21e3c40984f90af105ee2ea83a719dd0546043805526f60302043c153178e32d40608087193e20e40a8958d191505c62ea81712b0655aa0a8c0c12112224c47f80c90d8a32c2043c15302a22db45e3817b1192021a0bdcb6d112254620b1c315113905461f98153178e32d419a815118863c2c663850b113a0e7c2e48c8a82a30cd406086570a9a20d40208151207a117c3eb41258c7618040928dba82a74f4c06041258c3e536208fc6510fc50466224818b023d03ce0d2809d00263dcc063c3a7074a052a04ec09d027205640bc81d0813b094c136812280bf1c6c0ec405b80b64f8401f809d028a044c1f680c702ae017c66f803c818f00fc1f6841706560aec04196350422048a04ec05b022610141f483a3064a0cc401e805f0bca020c077811c80b7108c121809d07460fa4089840501fa0cc4463803d228a504406380d900b6517a063c11307460fa4198803d080a03f4466886d118e45140729487049606b43e694c3085a030204ec03f03fe00fca2884e30289015602a8bfd024a20e41d8809d170601545fe958d202a0e945fa409d824a01549f58bfc80ab01540b3812480ab015459483ed1812027460684070c96031c5ed8d7917d2105c15d832b2c6a52a2063c09d181a101c02a8b29024a09745f48323277e1e3c362807b180e1e645fa4055813a01545c18423024a031c41a827f089a2fd2063c6c5024902764c7812480df0c7c1984055a802049201cd3a51811005e415817a800b00e4117800508460d2402a81bd002e08d4029810b0502186200bc2691582005a02ac00508460fc41a493c912e623441408428807308cc0028cfd0a16042c08380ef0f9a10e40de4021a74600b2001c0032afe34d411080030232045c01c80dd12d600840878169046a100c67e403999fe05a403d878f0f4e537c0b8820a8007000c1998003271e0152001c18528a2037408c8003046a0cac1e6829d04420fac3278225013a01bc8708015198a031c46381530071000ea2880550232061406e822103ce089411c800281d757948be841e813b05a41d0822080ab046408b818500aa03ac04e889d11224224a9f816881d708841428cff02d2002c1d390e0813b03ac06e95c5035a20dc20787cd01e5015604e8117030a001c12d8055041502760c28409080a103411a82212332037202ac185022e001c0d9864d281a1eec0b481650f4e0da2007c05502460eb402a8123025a0e9c6bd803f02320cd47f8831f001e042a02ac19103ce02740ea8349025a0e9c202829b1ee6069415085f1201a015491b8f9b1b6a07c40948163252e4a4419a82012905015602480551d363f1404582a502320cd47f842a18542064214dc19105360a86150819e8537094c0b2809d03aa04b41d385f11f4606b4a0881290c9e005204ec09d04a60a840cf85f103aa04b41d3941102520a6c327904503da0052150c50b02590276096809d0a16067a04ec1d5025a0d2404e829b874e101421488c70fea504409480ef033a047204ec3a7080a10a446381e725da3e0c094809d0349) (q (ReplayFast.packedGroup 6 0x526000803f024634d40fa812d0052064412e810b006223248a493c9023a232c4459443033e0c8c20c86610dce06b40eb81cd070e04e47f8901501da45343b7876b0c0a0aaca41852e80530034094864f1a6a000401f81f5024604b46bc810b082e0c941d093f70052036c394809a801b0524a4c819100024f840858d35025a00fc0fa800c829350440cf40ed81da01bc101413d8f121fea097c05f024503068139019018240d2095cf7900863c72044c3ed084900be12e83250486044c09e81490112059c32b832101160314458889510da04ac01e802f0d8a04ba017c3f3083205c40d6802f04bd04ae6cd81e101b604ac298811b0bea09aa017c3f30baa00bc078839f2af231420b3c32506422e7a0b1c56704860c94029812d011206341d9831d27c2039cafa888f0145056e008803c82a340d408f901882930c845f3412f82260c940974089a7a60c749c7825d04850126024815b00e6081c04481a082873bf42818e808073192c0da40178072058c01c87291a6a30d41f6801716760c940f9814317ba014c5ca83a72c82192c0b38c44807307cc41a8d35186a005c59d81f30072014c5ca83a702a23124203832504ca1c7c045863d029215049c187711dfe046c27f84cf1de100e669a8c35002e2cec1928038829334d461a801716760c940a4805300732f740a18039189105260b48149002e07cc52f80a882d334d461a83ed002e2cec0f9872902d2014c5ca80a9074e151c39e8c492c82192c622874107fe17d498281b92aa1052669a8c3507da005c59d81f302921ca43ac875b02d2014c31e8b9501520e9c39e8c492c82190c32586810bea31120b4c017167634d461a832517ba050c0b1c73d189105260a48c4902a307cc41886552935052600b8b3b1a6a30d419281f302862f7402980a90a8e0ffc1959551260a01dc2944017807231240f993a517ba005c0ba8c348073263c0f940178286101c0f98017185a33f45ca940116760c8c01c8c208287101c0a181c11675050e19a81f30a9a101c0a18b9513060e9c68a85030a0a0a4c99690c6828750040f94039985a020c5ee840719fa2e5401c81f2802f101c00b81531675005e19a801706fe308200bc335075a0c7c00b41378dee3d2a097cc5f06422d7a010c3d3078e0082092c489051202d405090a321960a3c84140098946002208fc4a50011046e29a8008822f127c0044111893a0022076c5db001103a624c800881c3124c00440df8922002206ec48d001103062458008817b121c00440b98956002205ac4a70011017619e805c81670e9cac540a3aa32028a058c545023502ae10481c880a7044c02940a589c6134a050c49b001102560c8809503e502460c7823b19fa0642002c00503fd023e97586a7072a0f2429d408d807e0002043c54525b901ee30086790ce64ca2037c08d001101aeb2c8008804b01cc146401d803a0094053406383d2018c0f681f71d21018e7c88f6d03e23a2a030c08f09ce002202fcd35007e017c0c7803f00b6052a02fc03f2932051402f825d04e1017e01f94f7029501761d68f0880ab02440044033818e084c0c0400789ca001a014c12d2c8204a2003c1cb0011000e27081a900110006001805507fa08a41d6802900020e6c4ff8d0101c201fc003922b05d6198c05c80b50b6d001e02a80032742082c0148117075a00cc00080e1000e1f1c11483fd0736088419e93c12b421e3c3cf805f2a5a51b44b3805d0309000606e805500064e84114829d046a00a408b83ad0066088419e83fd000210640c28ddb2a5a1e3c1bb824500c2071c1d3876f202900a602a80030b4600a2030c033044252b408b400180aa0cf41d694fb0006554c114829d07fa53fc13791b9261e01fc030806300020f9415e82cb0221018e1fe952f0111018603f80550006554c19e83fd04520b1417f91c12a5e04dc3bf835329b60a5202ec1b30c9a451448196870b62472411a405582d200cc001822100a6045c02a80ef04150156019822102d2000c029811707460fa402a81850a16344401e88c70be250440ce80dc80ab0c3c00140338aca000a014c0030022001a00bc1831219002669a8009002e327c4c78176802f002469a8177002e18040048d3502ee018400bc0091a6a05dc9e88d35001200cc64d80291866005c02a8c9900ba2edc6e6889311fe556c064878f00f631ea02ecd350012183c0bb40339a6a002400b8055005230cc64c962f07ce31ea014cd35001200a464d801700aa002469a81770bee194402e8b5d00664d8430f95e1116100ce69a8009106a05da014c40d002e015469a8009193200a412d8bb6805334d40048c99002e015402e8b5d00c606b40148979113a521c62e8dd70f5a00cc13e4029802e002469a889100520fec1d5833d1ba60152031cd350012005c02a95c5113a2244014833d07560fec6e9405d9a6a0024b468c33081a193c0bb801700aa1534a00883500ba2edc64d87cd0bee047c51981ad082a326202ec59d002e01540048d3502ee1534a008835176e05cca06825b02ca31ec0928c98809f06947c14043ac6e591a01bc1b32a19005e9f280090aca05da004c017131e002200ac7250e621dda004c0170012059c0434009802e010c02a83ff07da00540048037150a0c940278c2b0c9e35e42694037802e010c02a8437006e02a40098009074e) (ReplayFast.packedGroup 6 0x662018c00900020d7c00b80e3027e036403288c922920fb41d3831f066206540218031028a026467e86ad001d00c600480010196002a00dc3350a8a0862008d39f2bfe1dea004cd350062002400b818c8013016c44e88910062014c009808b022600fc019800928a2039c206864f00360044458800f00ce1b8401e81b32b2a05946fa4067822602a408d8ea080b7014c009803128a2039c0898011290e335c11b810280a700c408980bb002100c60188053001500c600b945100c200fc0898011002600cc02d808b031e038c0c483250062232c31f888b0d5a00f41ff842f02ca07f426c820480c3010c202840327c20182021c017049d00c6009805b012100360df8441006217e41d98af9001a024a018c0930062010c357841719c9010e021865907b20d0c0b684f101ee4f0c0a0852727be520c50c40318062103c1d9843107923392018c093066a00c2021cac1002100c61d98af90bfe003623f93fb07150026018800900ce4e3a004c54500ce1504000803102c6014c006801128a214f429884c90146031402180db112a1d0415d809b10da0f1c09985b5010a3fcc00486090a41019e19585450a820004199803102c651442988053001a010e00084c901ca073c11180a5020500c62a280310a8200040218d3500cd010e2a28541000203941249451048214f40548013011a01bc2988043028a0e94190813110da233403580890666039a035c0010246004a021c5410a8a000400985310c9e0c1a018c5450a820004009808300620234006853d00de02a47448043018a39ea033c22f00b6040a030c0170465014674d87f71d4500ee15f826f25d5005ea288d350076005c19c805100020344007801300c21c7c00582170295018602880010a8a0144000833500c2034c17280ff02fd0186028800100c2033416f406180a2249c000405180a2005c3798113007a0ce401d80130226005c20c866104ba0c3c13d800f006204bc8ea8dc9074606b444988911116232407681fd01fa14f409081270255014600b8339007610640c0814b0cc20c3c4b0800f0062036c0829089018a4754189889503ae21b402885310a7a01aa028c1130256046c389860508b60e1403095e31e2500ee00b860902761bcc0ad800b0175008e0e180b70295005e07a81131a6a00460088001011a00ec00b8159004604ba01dc03b002e004401181c3001e510c01e806701e100ee00b801100760744a2881bb19fe008c007403b802e514413a80ef027d005e046800100a600ec00b800b029500ee00581c2802f0004029803a802302340008011007a005c04a800f28a2014410f81bb0386055c67f81d102c60292028d451001e00ec0a2814b025e138c0ac81ff02c617fcb6d81ab065615d47fc403bac5e003a00bc017003637d400b80510206000402996550296070c3cc8181042a022c75383ff06560aec01d95d880a3000400b814b03865144073818d06c6521a00bc00100a6005a008c051002202cc0008017802e063c02d8158802f514406180170476375407140c38002016c00940b3a8a2052c0e1818d01ce060466b889d11fa0322028c00f048e002c0a581c3031a15440bc95e50c9a223c44988f511fe1e6407584f90afd013e04e804e802b0054028846e805f09bc1ce4023804600bc08580c3005f00bc06b80cf01f500be89c85652d1a00040178013018e0ffc1b3823f0c3a006c0b2825d293209ec04488cb1116111c05940318062003a094c3c726d5048e0378e98823b3a740888ea4822b3de47be80b91d11043e08a810f022e04447714115a1d63b7c08f90f8821f3b6c05c90ee821b3efc08b8fba820f105c4a590a924590376755902501ba40c205ac1511d41018e03181e7106a0272031c0b50c1a079c031851b00de046c77f406383ce06948d8860d08be02d4083824d238e1dc42308019265e1b5c04e832f22d201540d181df0a06037c03185f70c2a39f2083c0b50c1a4cbc8d891c700aa043205ac1e70a820272031c10703f2043405a80631dbe0e1c0ef410d82863c1a083cefb06b23c0a05ed025207a02f481840c18182041c80e80bd2055041e08880df202d032e19a80d505ee0fb42a283352a5a20443c7871f0ac20ad418087090ee9017e046854503a6041c03288c7075a032a005c05f0015042eb46808c81eb5a34000405fad1a003ca28800112c2043c13c957f002633f402f400b81ea0434a28824f001e002c00284170576054ca0a80008017003c04680450026514412783eb074e042c214800b01b1043607a9451049e08cc085800f031e02441d080450c320002085c2bb082e505404640f5801e03d408a8001066a011411d854504b20c7c46485571fed03d60078115000203d402283a7002503d60079451049e0fac21488c9112203d400084e304c103d600783eb28a2093c21488c90866120c19a964b0e3e02fc2818545201603d41d691fc815f43844648891198e42240aa403182de017a014c1810206052c52c8198801f00340228d350052003c09c4029ad1a003669a812d000200fc09183a11a6a000401f800d00520644a21819f024607d4096825d021600c44649149279204741b781290c96101c4638975103a1ca4465888b064644ec3d684190cc2052405781392aaa45348ea8105035a0b7c076845b0a7a1c4c302806106e659dc18082870219))) (q (ReplayFast.packedGroup 6 0xf541ed822b003e003401181e500fe00741ca402387aa0f6c1cb801d8fb636aa002c3051cb6008a001c01f003a04dc0019279000a1fd401840058042000c9978021001a000c00292790e6a009600990fd00c6045200ec0190042000c30a802d003a1492002d32301561a0c1fe805c8007001419a8025000616ec7a5802f0fea0a62017c335228100960028335041a495c023802f041a00942dd80c0800b483c00185bb026e4abc002894b19a202d401b80190ef21dc416482d305ae41a41c1944a800b000c2dd8f4b0d3a252c002820f00da0eb40c34037806e33b40888ce0806f02e408b8e2e800b000c01b815f0b7604dc083967500324b7c0024037800616ec00682fc806700cc086811f01723ee2018c03b006e00c40708f0e807744b488e80e91dfd00c606f80368037003c01386390036276434f845e8047003c04080230072079c0184039803a14343544023801e009c92a850d0d52004c0119208800f001c0544037a24602e477c401b8036009c2c086a8806b402c8078111200d00ce7488e8f02223a4a018c1610a2e144c4b140178032005a000c07b000100be0ee8000805b069c000402b8c620002014d2470001009e33980008047180c00040218c02000200fc5f7000100763298000803718ec0004019906a000200bc6890001005633f8000802319ec000400f8cf20002006c60f0001002e30580008013150400040078a860002002d2450003002400083350a8a0034002800b001e053c0698013000e1c4c968931b00aa3a6474b8e9d1d420a5c0508050800f00240008335000a00ac0048001066a1514002814f001e0034a4183110006001c3ba86e32509003e00280090002151419a814c801700240228000800b0024000800b0036003469a800900020cd42a2800b002a09ec01a8017002200640198013000a003c0fa801d015e024200ec0191a6a003400b80290319001601a80110032001400480011a6a035400e871f003e5a44011401f806a004400c804e803b00d400480010a8a0cd40848774803334d400480010a8a0082002c7290022003469a800900020cd42a2800b002a09ec01a8017006600dc018800507da0c7c21388c712ea00f401c881c8023003400480010d5e1f3400887290e9e481c00c87f5003a007c0f185ae803f1f340048001066a007c1ec83d3057a0e740ed807d04c64a5200fc7cd001a1abc0048001066a151417382e3026a27dc9a9401d8012000401a80131a6a00cc19a8545001600540428017061a0ffc0d6800f2bde0a0a00cc33507324bac0f181db04c60b9c016803e802300d400687cd0012000419a85450022006403a91c10eea582c00e83ff01aa095c1338397009208fa00ec035001a1abc69a806901e500663e6800b001200042a283350732078c0ed826300320a1c3ba802d011d00663e687092b9900460048001066a151400587f30fea1dd411e8286801700d4006800900021a941a287c1294e002c00886af0d2600643f4801e80331f041a286930a8a0cd43bc8d2d0fda00740218399078e078c1318256802300640084021815a009a00cc36f00321c7c00f83b300a5007e00c875d006a582c0048001066a003435294a705210066005800d0d4a529c3e08035001200042a283350eea1fcc04789d30251002e69a800900020cd4a28800d0d4a529c01a8729008a00643a780210ac2007c01b861f1c7e002a010c69f0fd2010c01d821c80330024000833506de0034022869f0b721a94a5387c1068a151400c80110d260fe405380d300960b943a682910fde0492008c0090002011400686a5294e1f041a286ab0d3e00d400b83350022034c036830d04ae00ba008c0090002003435294a7068a0dbc355869f006a151419a801100820354010802f00921cd2029c0351a6a005c02980b30331014e01a804f8026003469a945104f6005c02d8004808300240008045009d00660048001008a0cd41b7800d0d4a529c3e083450d561a7c01a8545003201cc03880770ae20044186802f25a64b9c094825703361e3438f80bf038a003a00ac82b0082005201ac00900020cd41d685c300a6016404f809700be0eb419e94fb00120004066803500c20ad420e87c1068d018638983ad067a53ec1fd80090002151400b83350eea1c94137839906e648aca2d81fa80bf00240008059012e34d400680f907f6151400b94a722d2558406d8147001e002c18a818d09a2039a02dc31f074e099202cc0530012000419a83ad0b860cf4a7d8045002e0094053807507321f2c3e0830080a700240008335075a170c00686af00a6029c92b8075252d014e70783ad067a53ec00480010a8a17ec11e8300807f0f24a60816a801b014c00480010a8a003402c870d0e8204042c7803f003e0b0202cc00900020cd4006808680a70024000800d0a8a0cd420980b0807f00240008545066a1ddc3f28774801b00fc00680090002016401fc05b27c21c7c01f806100620fb4b30801712ce25cc468842900a60e9c11d40538012000419a95f4807f1c7c0298009000205f419a837f03a600fa02dc3ad07660024000871f00a6074c007809d107d014e029828b06de0a1a029c009058e0002021c7c12c8900fe00781c301d6052a01ed3f512fa25fc45188d1001601840098f0b1616017c0aa4037802e06340738181006e0662011c1810046) (q (ReplayFast.packedGroup 3 0x1600c80288007002c00e800d000a130c00140018002001e005801f003a252c3ef83988003007400680130036002c003803302323534182800f004e005400f80210a1a00e4000815d0f1604f2003c00b001a001c005801d003e008c4a580251f6a04447db4025801600947df829f1f6100960888fa48047006c7ce401d8036002c00e8023002a0372011c00d0016001a00ec01b001603043f880bc8037002c00f800d00424c8400d801d0026183408c401d80da118200dc023004e0074005841923aa256c18285110035008e00580210056002c01091c7001a002c0108023009a015c012402380160084230401d845a) (ReplayFast.packedGroup 2 0x12005c00480010fea1fdc005801f0042000c81e904f022202e481280791d55000e00480010fea1fdc005903d209e037c81840018036002c0068013003a000c0008005001e0044003801500ee4aa401a81eb1eea413c088903c802b043c0f7811d1d41)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39496 : (runProg 6 (evenMask 217) (s39496,get4 s39496 0) p39496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h38 h56 h62 h64 h80 h84 h86 h91 h102 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3103 124),(R (R Z7431 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z4119,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1553,Z5142,Z1553,Z1553⟩,⟨(R u124 Z2280 124),Z6480,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u65 Z129 65),Z3427,Z7524,(R u65 Z129 65)⟩,⟨Z936,Z4427,Z936,Z936⟩,⟨(R u103 Z1810 103),Z5603,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2482,Z6725,Z2482,Z2482⟩⟩,⟨⟨(R u103 Z336 103),Z3715,(R Z7726 u64 64),(R u103 Z336 103)⟩,⟨Z1175,Z4690,Z1175,Z1175⟩,⟨(R u38 Z1937 38),(R (R Z6044 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨Z486,Z3894,Z486,Z486⟩,⟨(R u91 Z1388 91),Z4910,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2164,(R (R Z6312 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u49 Z2902 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3258,(R (R Z7450 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z616 u80 80),Z4162,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1595 93),Z5228,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2315 109),Z6534,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3464,Z7590,(R Z188 u84 84)⟩,⟨(R u20 Z999 20),Z4452,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1832,Z5732,Z1832,Z1832⟩,⟨(R u113 Z2509 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z365,Z3760,(R Z7781 u64 64),Z365⟩,⟨(R u20 Z1207 20),Z4751,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2021 103),Z6122,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 (R u38 Z2742 38) 62),(R (R Z6940 u16 16) u80 80),(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨Z506,Z3998,Z506,Z506⟩,⟨(R u20 Z1424 20),Z4969,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2193,(R (R Z6336 u16 16) u80 80),Z2193,Z2193⟩,⟨Z2982,(R (R Z7299 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R (R Z7471 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z4210,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6572,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R u38 Z256 38),Z3595,Z7639,(R u38 Z256 38)⟩,⟨(R u93 Z1082 93),Z4532,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,Z5954,Z1851,Z1851⟩,⟨(R u49 Z2528 49),Z6811,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z392,Z3820,Z392,Z392⟩,⟨(R u93 Z1287 93),Z4783,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6208,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7021 u64 64),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z537 u27 27),Z4029,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u29 Z1473 29),Z5014,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z6402,Z2235,Z2235⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R Z7398 u16 16) u80 80),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,Z7489,(R u1 Z91 1)⟩,⟨Z830,Z4369,Z830,Z830⟩,⟨(R Z1760 u102 102),Z5536,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6640,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z305,Z3645,Z7673,Z305⟩,⟨(R u86 Z1142 86),Z4586,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨(R u49 Z2578 49),Z6832,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z4853,Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6270,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2879 120),Z7089,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4078,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1497 93),Z5068,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2257,Z6436,Z2257,Z2257⟩,⟨(R u124 Z3087 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3151 93) 109),(R (R Z7435 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z595,Z4124,Z595,Z595⟩,⟨(R u29 Z1567 29),Z5151,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2284 124),(R Z6492 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u20 Z153 20),Z3433,Z7533,(R u20 Z153 20)⟩,⟨(R u91 Z979 91),Z4431,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨(R Z2486 u80 80),(R (R Z6749 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z343,Z3725,(R Z7740 u64 64),Z343⟩,⟨Z1186,Z4707,Z1186,Z1186⟩,⟨(R (R u38 Z1946 38) u46 46),Z6054,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6870,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z492,Z3974,Z492,Z492⟩,⟨(R u91 Z1395 91),Z4916,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2177,(R (R Z6317 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z7216,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3263,(R (R Z7454 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4167,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5236,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),Z6542,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3495,Z7606,(R Z192 u84 84)⟩,⟨(R u20 Z1003 20),Z4468,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1836,Z5742,Z1836,Z1836⟩,⟨(R u113 Z2514 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3764,Z7801,(R Z374 u16 16)⟩,⟨(R u86 Z1230 86),Z4758,(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u103 Z2026 103),Z6146,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2787,Z6952,Z2787,Z2787⟩⟩,⟨⟨Z510,Z4007,Z510,Z510⟩,⟨(R u91 Z1440 91),Z4978,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2205,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2205,Z2205⟩,⟨Z2992,(R (R Z7305 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R (R Z7475 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z724,Z4216,Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5297,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),Z6580,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z268 u22 22),Z3615,Z7645,(R Z268 u22 22)⟩,⟨(R u86 Z1125 86),Z4550,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1855,Z5968,Z1855,Z1855⟩,⟨(R u113 Z2551 113),Z6818,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z402,Z3825,Z402,Z402⟩,⟨Z1307,Z4819,Z1307,Z1307⟩,⟨Z2074,Z6224,Z2074,Z2074⟩,⟨(R u103 Z2832 103),(R (R Z7072 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z542,Z4046,Z542,Z542⟩,⟨(R u93 Z1485 93),Z5036,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2239,Z6410,Z2239,Z2239⟩,⟨(R u124 Z3033 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,Z7495,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4380,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨(R (R Z2456 u46 46) u64 64),Z6656,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z317,Z3656,(R Z7681 u64 64),Z317⟩,⟨(R u86 Z1146 86),Z4651,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z6839,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,Z3874,Z465,Z465⟩,⟨Z1347,Z4862,Z1347,Z1347⟩,⟨Z2136,Z6288,Z2136,Z2136⟩,⟨(R u120 Z2883 120),Z7112,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z567,Z4082,Z567,Z567⟩,⟨(R u29 Z1501 29),Z5105,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2267 u60 60),Z6450,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3091 124),(R (R Z7419 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7441 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z605,Z4139,Z605,Z605⟩,⟨(R u93 Z1581 93),Z5173,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u124 Z2288 124),Z6504,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u20 Z161 20),Z3452,(R Z7556 u64 64),(R u20 Z161 20)⟩,⟨(R u20 Z991 20),Z4444,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1824,Z5637,Z1824,Z1824⟩,⟨(R u49 Z2496 49),Z6771,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z347,Z3733,Z7748,Z347⟩,⟨Z1193,Z4737,Z1193,Z1193⟩,⟨(R u103 Z2007 103),Z6070,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z2668 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z498,Z3979,Z498,Z498⟩,⟨(R u91 Z1406 91),Z4926,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2183,(R (R Z6322 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u62 Z2952 62),Z7265,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3298 120),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z671,Z4172,Z671,Z671⟩,⟨(R Z1653 u80 80),Z5246,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2323 109),Z6552,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3540,(R Z7617 u64 64),(R u1 Z207 1)⟩,⟨(R u20 Z1007 20),Z4516,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1840,Z5773,Z1840,Z1840⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3771,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u86 Z1241 86),Z4767,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2030,(R (R Z6174 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u120 Z2815 120),Z6972,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z517,Z4021,Z517,Z517⟩,⟨(R u124 (R u91 Z1446 91) 124),Z4985,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2212,Z6352,Z2212,Z2212⟩,⟨Z3016,Z7324,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,(R (R Z7479 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z4231,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u38 Z1723 38),Z5510,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u109 Z2409 109),Z6602,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z284,Z3619,Z7653,Z284⟩,⟨(R u86 Z1133 86),Z4563,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1859,Z5974,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6822,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3848,Z406,Z406⟩,⟨Z1317,Z4827,Z1317,Z1317⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2871 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4051,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1489 93),Z5046,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z6417,Z2243,Z2243⟩,⟨(R u91 Z3044 91),(R (R Z7406 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R Z7500 u64 64),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4396,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),Z5567,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6668,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z326 u39 39),Z3691,(R Z7696 u64 64),(R Z326 u39 39)⟩,⟨Z1151,Z4655,Z1151,Z1151⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6016,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2604 113),(R Z6847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨Z1352,Z4884,Z1352,Z1352⟩,⟨Z2150,(R (R Z6298 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u120 Z2887 120),(R (R Z7189 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z574,Z4095,Z574,Z574⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5114,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u124 Z2271 124),Z6458,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3095 124),(R (R Z7423 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3233 u61 61) u64 64),(R (R Z7445 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),Z4148,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5186,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u45 Z2306 45),Z6516,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z176,Z3458,Z7572,Z176⟩,⟨(R u20 Z995 20),Z4448,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨(R u49 Z2502 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z357,Z3741,Z7769,Z357⟩,⟨Z1198,Z4744,Z1198,Z1198⟩,⟨(R u103 Z2011 103),(R Z6098 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2708 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3984,Z502,Z502⟩,⟨(R u91 Z1410 91),Z4932,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2187,(R (R Z6328 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u62 Z2965 62),(R (R Z7293 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3309 124),(R (R Z7465 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4200,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1657 u80 80),Z5263,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2328 109),Z6564,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3560,Z7635,(R u65 Z232 65)⟩,⟨(R u20 Z1011 20),Z4528,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1847,Z5838,Z1847,Z1847⟩,⟨(R u49 Z2524 49),Z6806,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z385,Z3794,Z385,Z385⟩,⟨Z1254,Z4774,Z1254,Z1254⟩,⟨Z2048,Z6186,Z2048,Z2048⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7000 u64 64),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z533 u27 27),Z4025,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u124 Z1455 124),Z5005,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2223,Z6366,Z2223,Z2223⟩,⟨(R (R Z3023 u27 27) u60 60),Z7354,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3340,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),Z4236,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1752,Z5516,Z1752,Z1752⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6625 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z295 u102 102),Z3637,(R Z7666 u64 64),(R Z295 u102 102)⟩,⟨(R u86 Z1137 86),Z4569,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1863,Z5984,Z1863,Z1863⟩,⟨Z2574,(R Z6828 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z421 1),Z3854,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1327,Z4833,Z1327,Z1327⟩,⟨Z2107,Z6248,Z2107,Z2107⟩,⟨(R u120 Z2875 120),Z7083,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,⟨(R u93 Z1493 93),Z5062,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2249,Z6424,Z2249,Z2249⟩,⟨(R u124 Z3083 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3418,Z7506,(R u65 Z125 65)⟩,⟨(R u86 Z926 86),Z4404,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u103 Z1798 103),Z5580,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2472,(R Z6708 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z331,Z3706,Z7706,Z331⟩,⟨Z1158,Z4672,Z1158,Z1158⟩,⟨(R u38 Z1930 38),(R Z6028 u64 64),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2614 113),(R Z6855 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,⟨Z1356,Z4897,Z1356,Z1356⟩,⟨(R Z2157 u46 46),(R (R Z6306 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u120 Z2891 120),(R (R Z7194 u16 16) u80 80),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z581,Z4099,Z581,Z581⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2275,Z6468,Z2275,Z2275⟩,⟨(R u124 Z3099 124),(R (R Z7427 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3104 124),(R (R Z7432 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z590 u16 16),Z4120,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1555 29),Z5143,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2281,Z6484,Z2281,Z2281⟩⟩,⟨⟨(R u65 Z130 65),Z3428,Z7525,(R u65 Z130 65)⟩,⟨(R u20 Z946 20),Z4428,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1815,Z5607,Z1815,Z1815⟩,⟨(R Z2483 u80 80),(R (R Z6733 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z340,Z3716,Z7733,Z340⟩,⟨Z1179,Z4691,Z1179,Z1179⟩,⟨(R u38 Z1940 38),Z6046,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2628,Z6864,Z2628,Z2628⟩⟩,⟨⟨Z488,Z3923,Z488,Z488⟩,⟨(R u91 Z1389 91),Z4911,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2170,(R (R Z6313 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u49 Z2907 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3259,(R (R Z7451 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),Z4163,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1606,Z5229,Z1606,Z1606⟩,⟨(R u109 Z2316 109),Z6536,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z189,Z3465,Z7591,Z189⟩,⟨(R u20 Z1000 20),Z4465,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1833,Z5733,Z1833,Z1833⟩,⟨(R u113 Z2510 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,Z3761,(R Z7786 u64 64),Z366⟩,⟨Z1209,Z4754,Z1209,Z1209⟩,⟨(R u103 Z2022 103),Z6130,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z507,Z4000,Z507,Z507⟩,⟨Z1425,Z4972,Z1425,Z1425⟩,⟨Z2197,(R (R Z6340 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z2986 124),(R (R Z7300 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,(R (R Z7472 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),Z4211,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5276,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,Z6574,Z2382,Z2382⟩⟩,⟨⟨(R u38 Z260 38),Z3596,(R Z7642 u64 64),(R u38 Z260 38)⟩,⟨(R u93 Z1083 93),Z4534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5956,Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z6812,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z398,Z3821,Z398,Z398⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4813,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u103 Z2065 103),Z6210,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u103 Z2827 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z538 u27 27),Z4030,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u29 Z1475 29),Z5015,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2236,Z6404,Z2236,Z2236⟩,⟨(R u124 Z3030 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,Z7490,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4372,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1761 u102 102),Z5537,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u109 Z2424 109),Z6644,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z306,Z3647,Z7674,Z306⟩,⟨(R u86 Z1143 86),Z4587,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1868,Z5996,Z1868,Z1868⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1341,Z4854,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6272,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2880 120),Z7099,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4079,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1498 93),Z5072,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2260,Z6440,Z2260,Z2260⟩,⟨(R u124 Z3088 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u62 Z3176 62),(R (R Z7436 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z599,Z4134,Z599,Z599⟩,⟨(R u29 Z1568 29),Z5152,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u124 Z2285 124),Z6496,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u20 Z158 20),Z3434,Z7546,(R u20 Z158 20)⟩,⟨(R u91 Z980 91),Z4432,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1821,Z5616,Z1821,Z1821⟩,⟨(R Z2487 u80 80),Z6756,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u103 Z344 103),Z3726,Z7741,(R u103 Z344 103)⟩,⟨Z1187,Z4708,Z1187,Z1187⟩,⟨(R (R u38 Z1950 38) u46 46),Z6056,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u124 Z2662 124),Z6871,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z495,Z3975,Z495,Z495⟩,⟨(R u91 Z1396 91),Z4920,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2179,(R (R Z6318 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z7224,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 (R u120 Z3295 120) 124),(R (R Z7455 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4168,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5237,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),Z6544,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3501,Z7607,(R Z193 u84 84)⟩,⟨(R u20 Z1004 20),Z4513,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1837,Z5746,Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3765,(R Z7802 u64 64),(R Z375 u16 16)⟩,⟨(R u120 (R u86 Z1231 86) 120),Z4761,(R u120 (R u86 Z1231 86) 120),(R u120 (R u86 Z1231 86) 120)⟩,⟨(R u103 Z2027 103),Z6148,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2802,Z6953,Z2802,Z2802⟩⟩,⟨⟨Z511,Z4008,Z511,Z511⟩,⟨(R u91 Z1442 91),Z4980,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2209,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2209,Z2209⟩,⟨(R Z2997 u126 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R (R Z7476 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),Z4226,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5298,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2394 45),Z6584,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z275,Z3616,Z7646,Z275⟩,⟨(R u86 Z1127 86),Z4551,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1856,(R (R Z5969 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6819,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3830,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1310,Z4820,Z1310,Z1310⟩,⟨(R u120 Z2075 120),(R Z6232 u64 64),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u103 Z2833 103),(R (R Z7074 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z543,Z4047,Z543,Z543⟩,⟨(R u93 Z1486 93),Z5037,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7403 u16 16) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,Z7496,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4381,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1785,Z5546,Z1785,Z1785⟩,⟨(R (R Z2457 u16 16) u46 46),Z6660,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R Z322 u39 39),Z3671,Z7689,(R Z322 u39 39)⟩,⟨(R u86 Z1147 86),Z4652,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6006,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u49 Z2591 49),Z6840,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,⟨Z1348,Z4863,Z1348,Z1348⟩,⟨Z2139,(R (R Z6293 u16 16) u80 80),Z2139,Z2139⟩,⟨(R u120 Z2884 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z568,Z4083,Z568,Z568⟩,⟨(R u29 Z1503 29),Z5108,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2268 u60 60),Z6452,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3092 124),(R (R Z7420 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7442 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z606,Z4140,Z606,Z606⟩,⟨(R u93 Z1582 93),Z5177,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2290,Z6508,Z2290,Z2290⟩⟩,⟨⟨Z163,Z3454,Z7567,Z163⟩,⟨(R u20 Z992 20),Z4445,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R u49 Z2497 49),Z6773,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z353,Z3735,(R Z7753 u64 64),Z353⟩,⟨Z1195,Z4738,Z1195,Z1195⟩,⟨(R u103 Z2008 103),Z6078,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R Z6902 u16 16) u80 80),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z499,Z3980,Z499,Z499⟩,⟨(R u91 Z1407 91),Z4927,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2184,(R (R Z6324 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u62 Z2953 62),(R Z7271 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3299 120),(R (R Z7461 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z692 u16 16),Z4186,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1654,Z5258,Z1654,Z1654⟩,⟨(R u109 Z2324 109),Z6554,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3553,Z7618,(R u65 Z221 65)⟩,⟨(R u20 Z1008 20),Z4525,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1844,Z5774,Z1844,Z1844⟩,⟨(R u113 Z2521 113),Z6800,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3773,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 (R u86 Z1242 86) 120),Z4770,(R u120 (R u86 Z1242 86) 120),(R u120 (R u86 Z1242 86) 120)⟩,⟨(R u38 Z2041 38),Z6178,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6975,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,⟨(R u124 (R u91 Z1449 91) 124),Z4986,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨Z2217,Z6354,Z2217,Z2217⟩,⟨(R Z3020 u60 60),Z7344,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R (R Z7481 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z750,Z4232,Z750,Z750⟩,⟨(R u38 Z1729 38),Z5511,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6604,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u86 Z285 86),Z3620,Z7654,(R u86 Z285 86)⟩,⟨(R u86 Z1134 86),Z4564,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1860,Z5978,Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6823,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3850,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z4828,Z1321,Z1321⟩,⟨(R u45 Z2090 45),Z6242,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2872 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z547,Z4054,Z547,Z547⟩,⟨(R u93 Z1490 93),Z5050,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z6418,Z2244,Z2244⟩,⟨(R u124 Z3079 124),(R (R Z7407 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,Z7501,(R u65 Z116 65)⟩,⟨Z883,Z4401,Z883,Z883⟩,⟨Z1789,Z5571,Z1789,Z1789⟩,⟨Z2466,(R Z6672 u64 64),Z2466,Z2466⟩⟩,⟨⟨Z328,Z3699,Z7699,Z328⟩,⟨Z1152,Z4656,Z1152,Z1152⟩,⟨(R u38 Z1925 38),Z6020,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1353,Z4888,Z1353,Z1353⟩,⟨Z2151,(R (R Z6300 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u120 Z2888 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z575,Z4096,Z575,Z575⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5116,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2272,Z6460,Z2272,Z2272⟩,⟨(R u124 Z3096 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3234 u61 61) u64 64),(R (R Z7446 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z613 u80 80),Z4150,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5222,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6524,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z178,Z3460,Z7582,Z178⟩,⟨(R u20 Z996 20),Z4449,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1829,Z5711,Z1829,Z1829⟩,⟨(R u49 Z2505 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,Z3756,Z7770,Z359⟩,⟨Z1199,Z4745,Z1199,Z1199⟩,⟨(R u103 Z2013 103),Z6108,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2720 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,Z3993,Z503,Z503⟩,⟨(R u91 Z1411 91),Z4936,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2188,(R (R Z6330 u16 16) u80 80),Z2188,Z2188⟩,⟨(R Z2970 u60 60),(R (R Z7296 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z3310 120),(R (R Z7466 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z714,Z4202,Z714,Z714⟩,⟨(R Z1658 u80 80),Z5267,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2356 109),(R Z6568 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3566,Z7636,(R u65 Z233 65)⟩,⟨(R u93 (R u86 Z1070 86) 93),Z4529,(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z1848,Z5842,Z1848,Z1848⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z386,Z3795,Z386,Z386⟩,⟨(R Z1278 u27 27),Z4777,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6188,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2820 120),(R Z7008 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z534,Z4026,Z534,Z534⟩,⟨(R u124 Z1458 124),Z5006,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨(R (R Z3024 u27 27) u60 60),Z7356,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R (R Z7486 u16 16) u80 80),Z88⟩,⟨(R Z773 u80 80),Z4250,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1753,Z5520,Z1753,Z1753⟩,⟨(R u109 Z2420 109),Z6630,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z300,Z3641,Z7667,Z300⟩,⟨(R u86 Z1138 86),Z4571,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1864,Z5986,Z1864,Z1864⟩,⟨Z2575,Z6829,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3855,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z4837,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6252,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2876 120),Z7084,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4071,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1494 93),Z5063,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2251,Z6426,Z2251,Z2251⟩,⟨(R u124 Z3084 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3422,Z7516,(R u65 Z126 65)⟩,⟨(R u86 Z927 86),Z4419,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1800,Z5598,Z1800,Z1800⟩,⟨Z2473,(R (R Z6716 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u103 Z333 103),Z3707,(R Z7711 u64 64),(R u103 Z333 103)⟩,⟨Z1164,Z4673,Z1164,Z1164⟩,⟨(R u38 Z1931 38),Z6032,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2615 113),Z6856,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z480,Z3883,Z480,Z480⟩,⟨Z1357,Z4904,Z1357,Z1357⟩,⟨(R Z2158 u46 46),(R (R Z6308 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u120 Z2892 120),(R (R Z7195 u16 16) u80 80),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z585,Z4103,Z585,Z585⟩,⟨(R u93 (R u86 Z1531 86) 93),Z5126,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u124 Z2276 124),Z6470,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3100 124),(R (R Z7428 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 (R u93 Z3147 93) 109),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z6 1)⟩,⟨(R Z591 u16 16),Z4122,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1556 29),Z5147,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2282 124),Z6488,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z141,Z3430,Z7527,Z141⟩,⟨Z955,Z4429,Z955,Z955⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨(R Z2484 u80 80),Z6736,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u103 Z341 103),Z3718,Z7734,(R u103 Z341 103)⟩,⟨Z1180,Z4692,Z1180,Z1180⟩,⟨(R u38 Z1943 38),Z6050,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u20 Z2644 20),(R Z6868 u64 64),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z489,Z3934,Z489,Z489⟩,⟨(R u91 Z1391 91),Z4914,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2171,(R (R Z6314 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u49 Z2908 49),Z7202,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3260,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4164,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1627 u16 16),Z5230,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2317 109),Z6538,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3467,(R Z7596 u64 64),(R Z190 u84 84)⟩,⟨(R u20 Z1001 20),Z4466,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1834,Z5737,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z369,Z3762,(R Z7790 u64 64),Z369⟩,⟨(R u20 Z1218 20),Z4755,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2024 103),Z6132,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 (R u86 Z2764 86) 120),(R (R Z6944 u16 16) u80 80),(R u120 (R u86 Z2764 86) 120),(R u120 (R u86 Z2764 86) 120)⟩⟩,⟨⟨Z508,Z4005,Z508,Z508⟩,⟨(R u20 Z1427 20),Z4973,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2198,(R (R Z6342 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z2987 124),(R (R Z7301 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),Z4212,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5292,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),Z6576,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u38 Z262 38),Z3613,Z7643,(R u38 Z262 38)⟩,⟨(R u86 Z1122 86),Z4535,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1853,Z5960,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z6813,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3822,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4815,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6212,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u103 Z2829 103),(R (R Z7069 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z539,Z4031,Z539,Z539⟩,⟨(R (R u29 Z1483 29) u61 61),Z5016,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2237,Z6406,Z2237,Z2237⟩,⟨(R u124 Z3031 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,Z7491,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4377,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z5541,Z1762,Z1762⟩,⟨Z2435,Z6648,Z2435,Z2435⟩⟩,⟨⟨Z308,Z3649,Z7675,Z308⟩,⟨(R u86 Z1144 86),Z4588,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1869,Z5998,Z1869,Z1869⟩,⟨(R u49 Z2586 49),Z6836,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1342,Z4858,Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6280,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2881 120),Z7107,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z560,Z4080,Z560,Z560⟩,⟨(R u93 Z1499 93),Z5102,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2263 u60 60),Z6444,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3089 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7437 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z600,Z4135,Z600,Z600⟩,⟨(R u29 Z1569 29),Z5156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2286,Z6500,Z2286,Z2286⟩⟩,⟨⟨Z159,Z3439,Z7552,Z159⟩,⟨(R Z985 u84 84),Z4442,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1822,Z5632,Z1822,Z1822⟩,⟨(R u49 Z2492 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3729,Z7742,(R u103 Z345 103)⟩,⟨Z1191,Z4733,Z1191,Z1191⟩,⟨(R u103 Z2004 103),Z6060,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6872,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,⟨(R u91 Z1400 91),Z4923,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2180,(R (R Z6320 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2942,Z7245,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3296 124),(R (R Z7458 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4170,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5240,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2321 109),Z6546,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z194,Z3506,(R Z7611 u64 64),Z194⟩,⟨(R u20 Z1005 20),Z4514,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1838,Z5768,Z1838,Z1838⟩,⟨(R u113 Z2517 113),Z6793,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z376,Z3767,(R Z7807 u64 64),Z376⟩,⟨(R u120 Z1236 120),Z4762,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u103 Z2028 103),Z6172,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2805,Z6957,Z2805,Z2805⟩⟩,⟨⟨Z512,Z4010,Z512,Z512⟩,⟨(R u124 (R u91 Z1443 91) 124),Z4981,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨Z2210,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2210,Z2210⟩,⟨Z2999,Z7310,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R (R Z7477 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z4227,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5302,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2395 45),Z6588,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u86 Z276 86),Z3617,(R Z7651 u64 64),(R u86 Z276 86)⟩,⟨(R u86 Z1128 86),Z4552,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1857,(R (R Z5970 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2553 113),Z6820,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3842,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1311,Z4821,Z1311,Z1311⟩,⟨(R u120 Z2076 120),(R (R Z6234 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2867 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4048,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1487 93),Z5041,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7404 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z7497,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4384,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u39 39),Z5550,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6664,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z3672,Z7690,(R Z323 u39 39)⟩,⟨Z1148,Z4653,Z1148,Z1148⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6008,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z470,Z3876,Z470,Z470⟩,⟨Z1349,Z4867,Z1349,Z1349⟩,⟨Z2140,(R (R Z6294 u16 16) u80 80),Z2140,Z2140⟩,⟨(R u120 Z2885 120),Z7180,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z569,Z4084,Z569,Z569⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5109,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2269,Z6454,Z2269,Z2269⟩,⟨(R u124 Z3093 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨Z607,Z4146,Z607,Z607⟩,⟨(R u93 Z1583 93),Z5178,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2302 45),Z6510,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z172,Z3455,Z7570,Z172⟩,⟨(R u20 Z993 20),Z4446,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1826,Z5642,Z1826,Z1826⟩,⟨(R u49 Z2499 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z354,Z3737,(R Z7758 u64 64),Z354⟩,⟨Z1196,Z4740,Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6080,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2682 49),Z6918,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,Z3982,Z500,Z500⟩,⟨(R u91 Z1408 91),Z4930,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2185,(R (R Z6325 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u62 Z2963 62),Z7280,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 (R u120 Z3307 120) 124),(R (R Z7462 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4187,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1655 u80 80),Z5261,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2325 109),Z6556,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3555,Z7633,(R u65 Z226 65)⟩,⟨(R u20 Z1009 20),Z4526,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1845,Z5778,Z1845,Z1845⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨Z380,Z3774,Z380,Z380⟩,⟨(R u120 (R u86 Z1243 86) 120),Z4771,(R u120 (R u86 Z1243 86) 120),(R u120 (R u86 Z1243 86) 120)⟩,⟨(R u38 Z2043 38),Z6182,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u120 Z2817 120),Z6982,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z525,Z4023,Z525,Z525⟩,⟨Z1451,Z4990,Z1451,Z1451⟩,⟨Z2219,Z6358,Z2219,Z2219⟩,⟨(R (R Z3021 u27 27) u60 60),Z7345,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z767,Z4234,Z767,Z767⟩,⟨(R u38 Z1730 38),Z5514,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u109 Z2411 109),Z6606,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u86 Z287 86),Z3632,Z7660,(R u86 Z287 86)⟩,⟨(R u86 Z1135 86),Z4567,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1861,Z5980,Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z6824,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3852,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1322,Z4831,Z1322,Z1322⟩,⟨(R u45 Z2095 45),Z6244,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 Z2873 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4055,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1491 93),Z5059,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2246,Z6420,Z2246,Z2246⟩,⟨(R u124 Z3080 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z7503,(R u65 Z117 65)⟩,⟨(R u20 Z898 20),Z4402,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u103 Z1796 103),Z5572,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2467,Z6680,Z2467,Z2467⟩⟩,⟨⟨Z329,Z3703,(R Z7704 u64 64),Z329⟩,⟨Z1154,Z4670,Z1154,Z1154⟩,⟨(R u38 Z1927 38),Z6024,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2612 113),Z6849,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,⟨Z1354,Z4889,Z1354,Z1354⟩,⟨Z2152,(R (R Z6302 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u120 Z2889 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,⟨(R u93 Z1527 93),Z5117,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2273,Z6464,Z2273,Z2273⟩,⟨(R u124 Z3097 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3235 u61 61) u64 64),(R (R Z7447 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z614 u80 80),Z4151,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1593 93),Z5224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2313 109),Z6528,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z182,Z3462,Z7585,Z182⟩,⟨(R u20 Z997 20),Z4450,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨(R u113 Z2506 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3758,(R Z7775 u64 64),Z360⟩,⟨Z1201,Z4746,Z1201,Z1201⟩,⟨(R u103 Z2015 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2731,(R (R Z6938 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z504,Z3994,Z504,Z504⟩,⟨(R u91 Z1412 91),Z4966,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2189,(R (R Z6332 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨Z715,Z4203,Z715,Z715⟩,⟨Z1659,Z5270,Z1659,Z1659⟩,⟨(R u109 Z2359 109),Z6569,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z244,Z3589,Z7637,Z244⟩,⟨(R u93 (R u86 Z1076 86) 93),Z4530,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z1849,Z5846,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6808,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z389,Z3799,Z389,Z389⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4778,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6192,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z7015 u64 64),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R Z535 u27 27),Z4027,(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R u29 Z1468 29),Z5007,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨(R u124 Z3026 124),Z7370,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4251,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1754,Z5532,Z1754,Z1754⟩,⟨(R u109 Z2421 109),Z6632,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z302,Z3642,Z7668,Z302⟩,⟨(R u86 Z1139 86),Z4572,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1865,Z5988,Z1865,Z1865⟩,⟨(R u49 Z2576 49),Z6830,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z4849,Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z6256,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2877 120),Z7085,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4072,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1495 93),Z5066,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨(R u124 Z3085 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3424,(R Z7521 u64 64),(R u65 Z127 65)⟩,⟨(R u86 Z928 86),Z4420,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u103 Z1808 103),Z5601,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2475,Z6722,Z2475,Z2475⟩⟩,⟨⟨Z334,Z3708,Z7712,Z334⟩,⟨Z1167,Z4675,Z1167,Z1167⟩,⟨(R u38 Z1934 38),Z6036,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,⟨Z1358,Z4907,Z1358,Z1358⟩,⟨(R Z2159 u46 46),(R (R Z6309 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u49 Z2895 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4104,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),Z5138,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2277,Z6472,Z2277,Z2277⟩,⟨(R u124 Z3101 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 (R u93 Z3150 93) 109),(R (R Z7434 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z593,Z4123,Z593,Z593⟩,⟨(R u29 Z1557 29),Z5150,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2283,(R Z6490 u64 64),Z2283,Z2283⟩⟩,⟨⟨(R u20 Z149 20),Z3432,Z7532,(R u20 Z149 20)⟩,⟨(R Z962 u27 27),Z4430,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1819,Z5611,Z1819,Z1819⟩,⟨(R Z2485 u80 80),Z6742,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z3719,Z7735,(R u103 Z342 103)⟩,⟨Z1181,Z4706,Z1181,Z1181⟩,⟨(R (R u38 Z1945 38) u46 46),Z6052,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6869,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z491,Z3950,Z491,Z491⟩,⟨(R u91 Z1394 91),Z4915,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2176,(R (R Z6316 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7212,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3261,(R (R Z7453 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4166,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1628 u64 64),Z5234,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2318 109),Z6540,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3489,Z7605,(R Z191 u84 84)⟩,⟨(R u20 Z1002 20),Z4467,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1835,Z5738,Z1835,Z1835⟩,⟨(R u113 Z2513 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z372,Z3763,Z7797,Z372⟩,⟨(R u86 Z1229 86),Z4757,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u103 Z2025 103),Z6144,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 (R u86 Z2773 86) 120),Z6949,(R u120 (R u86 Z2773 86) 120),(R u120 (R u86 Z2773 86) 120)⟩⟩,⟨⟨Z509,Z4006,Z509,Z509⟩,⟨(R u20 Z1430 20),Z4974,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2199,(R (R Z6344 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z2988 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,(R (R Z7474 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z722,Z4215,Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5293,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),Z6578,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u38 Z265 38),Z3614,Z7644,(R u38 Z265 38)⟩,⟨(R u86 Z1124 86),Z4536,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1854,Z5964,Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R Z6817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3823,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1299 93),Z4816,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2073 120),Z6216,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u103 Z2830 103),(R (R Z7070 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u91 Z541 91),Z4032,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1484 93),Z5020,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2238,Z6408,Z2238,Z2238⟩,⟨(R u124 (R u91 Z3032 91) 124),(R (R Z7401 u16 16) u80 80),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,Z7494,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4378,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1763 u102 102),Z5544,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2440,(R Z6652 u64 64),Z2440,Z2440⟩⟩,⟨⟨Z314,Z3651,Z7676,Z314⟩,⟨(R u86 Z1145 86),Z4650,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1870,Z6000,Z1870,Z1870⟩,⟨(R u49 Z2587 49),(R Z6838 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,⟨Z1344,Z4861,Z1344,Z1344⟩,⟨Z2133,Z6284,Z2133,Z2133⟩,⟨(R u120 Z2882 120),Z7110,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z565,Z4081,Z565,Z565⟩,⟨Z1500,Z5104,Z1500,Z1500⟩,⟨(R Z2266 u60 60),(R Z6448 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3090 124),(R (R Z7418 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7438 u16 16) u80 80),(R u1 Z13 1)⟩,⟨Z601,Z4138,Z601,Z601⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5172,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u124 Z2287 124),Z6502,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u20 Z160 20),Z3451,Z7553,(R u20 Z160 20)⟩,⟨(R u20 Z990 20),Z4443,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1823,Z5633,Z1823,Z1823⟩,⟨(R u49 Z2493 49),Z6769,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3730,(R Z7747 u64 64),(R u103 Z346 103)⟩,⟨Z1192,Z4734,Z1192,Z1192⟩,⟨(R u103 Z2006 103),Z6062,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 Z2666 120),(R Z6873 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z497,Z3978,Z497,Z497⟩,⟨(R u91 Z1403 91),Z4924,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2182,(R (R Z6321 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2946,(R Z7256 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3297 124),(R (R Z7459 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4171,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5242,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2322 109),Z6548,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3512,Z7612,(R u1 Z195 1)⟩,⟨(R u20 Z1006 20),Z4515,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1839,Z5769,Z1839,Z1839⟩,⟨(R u113 Z2518 113),Z6794,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3769,Z7818,(R Z377 u16 16)⟩,⟨(R u120 Z1237 120),Z4763,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2029 103),(R (R Z6173 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6971,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z513,Z4012,Z513,Z513⟩,⟨(R u91 Z1445 91),Z4984,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2211,Z6350,Z2211,Z2211⟩,⟨Z3011,Z7314,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z4228,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,Z5306,Z1712,Z1712⟩,⟨(R u45 Z2398 45),(R Z6600 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u86 Z281 86),Z3618,Z7652,(R u86 Z281 86)⟩,⟨(R u86 Z1132 86),Z4562,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1858,(R (R Z5972 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6821,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3843,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1316,Z4825,Z1316,Z1316⟩,⟨Z2083,(R (R Z6236 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 Z2868 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z545,Z4050,Z545,Z545⟩,⟨(R u93 Z1488 93),Z5042,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R u91 Z3041 91),(R (R Z7405 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩⟩,⟨⟨⟨Z113,Z3397,Z7498,Z113⟩,⟨(R u113 (R u65 Z875 65) 113),Z4393,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1787 u39 39),Z5566,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6666,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z325 u39 39),Z3675,Z7691,(R Z325 u39 39)⟩,⟨Z1149,Z4654,Z1149,Z1149⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6012,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z471,Z3877,Z471,Z471⟩,⟨Z1350,Z4883,Z1350,Z1350⟩,⟨Z2146,(R (R Z6296 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u120 Z2886 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z573,Z4094,Z573,Z573⟩,⟨(R u29 Z1506 29),Z5110,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2270,Z6456,Z2270,Z2270⟩,⟨(R u124 Z3094 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3232 u61 61) u64 64),(R (R Z7444 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z611,Z4147,Z611,Z611⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5182,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u45 Z2303 45),Z6512,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z174,Z3456,Z7571,Z174⟩,⟨(R u20 Z994 20),Z4447,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1827,Z5646,Z1827,Z1827⟩,⟨(R u49 Z2500 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z356,Z3739,(R Z7767 u64 64),Z356⟩,⟨Z1197,Z4741,Z1197,Z1197⟩,⟨(R u103 Z2010 103),Z6084,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2693 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z501,Z3983,Z501,Z501⟩,⟨(R u91 Z1409 91),Z4931,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2186,(R (R Z6326 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u62 Z2964 62),(R Z7291 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 (R u120 Z3308 120) 124),(R (R Z7463 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4188,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1656 u80 80),Z5262,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2326 109),Z6560,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3559,Z7634,(R u65 Z227 65)⟩,⟨(R u20 Z1010 20),Z4527,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1846,Z5782,Z1846,Z1846⟩,⟨(R u49 Z2523 49),(R Z6805 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z383,Z3793,Z383,Z383⟩,⟨(R u120 Z1247 120),Z4773,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u38 Z2045 38),Z6184,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u120 Z2818 120),(R Z6991 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z530,Z4024,Z530,Z530⟩,⟨(R u124 Z1452 124),Z5002,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2220,Z6362,Z2220,Z2220⟩,⟨(R (R Z3022 u27 27) u60 60),Z7347,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R (R Z7484 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),Z4235,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1736,Z5515,Z1736,Z1736⟩,⟨(R u109 Z2412 109),Z6608,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u86 Z290 86),Z3633,Z7661,(R u86 Z290 86)⟩,⟨(R u86 Z1136 86),Z4568,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1862,Z5982,Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6825,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3853,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,Z4832,Z1323,Z1323⟩,⟨(R u45 Z2096 45),Z6246,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2874 120),Z7082,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4065,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1492 93),Z5060,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2247,Z6422,Z2247,Z2247⟩,⟨(R u124 Z3081 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z7505,(R u65 Z118 65)⟩,⟨(R Z908 u22 22),Z4403,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u103 Z1797 103),Z5576,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2469,Z6692,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z330 103),Z3704,Z7705,(R u103 Z330 103)⟩,⟨Z1155,Z4671,Z1155,Z1155⟩,⟨(R u38 Z1928 38),(R Z6026 u64 64),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2613 113),Z6850,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,⟨Z1355,Z4893,Z1355,Z1355⟩,⟨Z2156,(R (R Z6304 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u120 Z2890 120),(R (R Z7193 u16 16) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,⟨(R u93 (R u86 Z1528 86) 93),Z5121,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R u124 Z2274 124),Z6466,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3098 124),(R (R Z7426 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3237 u61 61),(R (R Z7448 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z615,Z4152,Z615,Z615⟩,⟨(R u93 Z1594 93),Z5225,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2314 109),(R Z6532 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z185,Z3463,(R Z7587 u64 64),Z185⟩,⟨(R u20 Z998 20),Z4451,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1831,Z5716,Z1831,Z1831⟩,⟨(R u113 Z2508 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z363,Z3759,Z7776,Z363⟩,⟨(R u20 Z1206 20),Z4750,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2016 103),Z6114,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2734,(R (R Z6939 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z505,Z3996,Z505,Z505⟩,⟨Z1413,Z4968,Z1413,Z1413⟩,⟨Z2192,(R (R Z6334 u16 16) u80 80),Z2192,Z2192⟩,⟨(R u124 Z2976 124),(R (R Z7298 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R (R Z7468 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z718 u80 80),Z4204,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5271,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2362 109),Z6570,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3591,Z7638,Z247⟩,⟨(R u93 (R u86 Z1077 86) 93),Z4531,(R u93 (R u86 Z1077 86) 93),(R u93 (R u86 Z1077 86) 93)⟩,⟨Z1850,Z5856,Z1850,Z1850⟩,⟨(R u49 Z2527 49),Z6810,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z391,Z3818,Z391,Z391⟩,⟨(R u93 Z1286 93),Z4779,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2063 103),Z6196,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2822 120),Z7016,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z536 u27 27),Z4028,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1471 29),Z5011,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,(R Z6398 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3028 124),Z7371,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z776,Z4252,Z776,Z776⟩,⟨(R Z1759 u102 102),Z5535,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6636,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z303,Z3644,(R Z7672 u64 64),Z303⟩,⟨(R u86 Z1140 86),Z4585,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1866,Z5990,Z1866,Z1866⟩,⟨(R u49 Z2577 49),Z6831,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1332,Z4852,Z1332,Z1332⟩,⟨(R u109 Z2116 109),Z6268,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2878 120),Z7086,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z556,Z4077,Z556,Z556⟩,⟨(R u93 Z1496 93),Z5067,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2255,Z6432,Z2255,Z2255⟩,⟨(R u124 Z3086 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3425,Z7522,(R u65 Z128 65)⟩,⟨(R Z933 u84 84),Z4426,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1809 103),Z5602,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2478,Z6724,Z2478,Z2478⟩⟩,⟨⟨(R u103 Z335 103),Z3710,(R Z7722 u64 64),(R u103 Z335 103)⟩,⟨Z1173,Z4676,Z1173,Z1173⟩,⟨(R u38 Z1936 38),(R (R Z6042 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2617 113),(R Z6862 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,Z3886,Z483,Z483⟩,⟨Z1359,Z4908,Z1359,Z1359⟩,⟨(R Z2161 u46 46),(R (R Z6310 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u49 Z2901 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4118,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 (R u86 Z1534 86) 93),Z5141,(R u93 (R u86 Z1534 86) 93),(R u93 (R u86 Z1534 86) 93)⟩,⟨(R u124 Z2278 124),Z6476,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3102 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39496 ok39496)
