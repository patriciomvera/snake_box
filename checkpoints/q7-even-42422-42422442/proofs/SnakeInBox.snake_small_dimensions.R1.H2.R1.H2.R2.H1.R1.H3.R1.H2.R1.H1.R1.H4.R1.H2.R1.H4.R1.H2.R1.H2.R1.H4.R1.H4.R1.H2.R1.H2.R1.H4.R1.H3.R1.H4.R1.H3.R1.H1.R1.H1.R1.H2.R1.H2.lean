import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482839580) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 1135012670488936512) (lf 15772000427) (lf 15772000427)) (node (lf 1062962225558880396) (lf 85222083919892) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175186156) (lf 6125057700878335901710) (lf 16175186156) (lf 16175186156))) (node (node (lf 13490004103) (lf 878307492533633076) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 1080973873409228846) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1130537658029604902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852565098911132447113276) (lf 1062930883168305172) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161207443) (lf 1144037463741677664) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 9298122893429356281928) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 129752774836304) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 1062939679261327396) (lf 3162407) (lf 3162407))) (node (node (lf 10551960982613777399822) (lf 1144046257217454108) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 698140415009931276) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 9076680864566774104072) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 8707836088069808390212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 1008893184392585246) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674276) (lf 1135030262674980960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 1130511268676403222) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662517) (lf 882783597659455502) (lf 16443662517) (lf 16443662517))) (node (node (lf 42334217805837) (lf 963875879145463872) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577405079) (lf 7527136372163099492404) (lf 16577405079) (lf 16577405079)) (node (lf 761931) (lf 138004547862576) (lf 761931) (lf 761931)) (node (lf 8523849825) (lf 747680006884605974) (lf 8523849825) (lf 8523849825))) (node (node (lf 810733704834072708) (lf 918826693429919772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091037) (lf 9372081008709192351820) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 138004682096744) (lf 942181) (lf 942181)) (node (lf 3506485) (lf 972868784883367974) (lf 3506485) (lf 3506485))) (node (node (lf 352291) (lf 9371729702649489375262) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 1130522263121756172) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726059) (lf 1062924286098735112) (lf 15906726059) (lf 15906726059)) (node (lf 3309933) (lf 1107994367903989830) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221568645) (lf 123156577935456) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 1080969475228434476) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852466197) (lf 828752501791981604) (lf 7852466197) (lf 7852466197)) (node (lf 2023667) (lf 7969669061156398088212) (lf 2023667) (lf 2023667))) (node (node (lf 7527046286980775231620) (lf 963880282359513160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515689) (lf 9371909858729212428340) (lf 1515689) (lf 1515689)) (node (lf 1728667) (lf 1130537659237564472) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 1062931982680129558) (lf 3211529) (lf 3211529))) (node (node (lf 5972877333) (lf 9297942725255005323292) (lf 5972877333) (lf 5972877333)) (node (lf 17114325151) (lf 1130484879457419272) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 6789068426640514777096) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 6979977264) (lf 3342661) (lf 3342661))) (node (node (lf 99517413499013) (lf 1080976071358775326) (lf 99517413499013) (lf 99517413499013)) (node (lf 972888033719779464) (lf 747682759824424974) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307900154029) (lf 7969732107153134878732) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375485) (lf 9076897092324469669996) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764917767) (lf 131952939393068) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 1135039059036438572) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 1130504672680280102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510779576) (lf 828743700665794580) (lf 16510779576) (lf 16510779576))) (node (node (lf 11745222795) (lf 1144026468625399884) (lf 11745222795) (lf 11745222795)) (node (lf 2056381) (lf 9298077853035035983936) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 1107993270875504708) (lf 16980386013) (lf 16980386013)) (node (lf 3391773) (lf 1071946878650023972) (lf 3391773) (lf 3391773))) (node (node (lf 1269907) (lf 7527172387765978988572) (lf 1269907) (lf 1269907)) (node (lf 5167947781) (lf 972862740790706184) (lf 5167947781) (lf 5167947781)) (node (lf 16443613413) (lf 7969741112153366380552) (lf 16443613413) (lf 16443613413)) (node (lf 3342673) (lf 1062950674377605176) (lf 3342673) (lf 3342673))) (node (node (lf 15503532199) (lf 810743601713020974) (lf 15503532199) (lf 15503532199)) (node (lf 42336231399437) (lf 1130534357884059662) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648378493627318318) (lf 972854491232206860) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 810737553593761820)))) (node (node (node (node (lf 548871) (lf 1144003926019784732) (lf 548871) (lf 548871)) (node (lf 8633859947400709554314) (lf 1008916278968844360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681671) (lf 1130522263658627092) (lf 16040681671) (lf 16040681671)) (node (lf 1974510) (lf 7305649321597894688782) (lf 1974510) (lf 1974510))) (node (node (lf 13490266249) (lf 131954483036212) (lf 13490266249) (lf 13490266249)) (node (lf 103915996881045) (lf 9298077843139431333934) (lf 103915996881045) (lf 103915996881045)) (node (lf 729175) (lf 138001057775664) (lf 729175) (lf 729175)) (node (lf 1139548160517701820) (lf 9002983966861419020308) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 172051) (lf 139654084452478) (lf 172051) (lf 172051)) (node (lf 4094009373) (lf 9371954905720602493000) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 138005084799056) (lf 1826975) (lf 1826975)) (node (lf 3326247) (lf 972867686445547556) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140077751713934) (lf 131952670916638) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466154191170060422) (lf 1130494775330652172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 8707754990291166740488) (lf 16577781959) (lf 16577781959)) (node (lf 3473761) (lf 1098986069003403332) (lf 3473761) (lf 3473761)))) (node (node (node (lf 872488965) (lf 1134996726899245086) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 1144052855092527228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184724396580940) (lf 137998776270870) (lf 184724396580940) (lf 184724396580940)) (node (lf 16443547829) (lf 972855590743834638) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797121271134789642) (lf 131954280783936) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1107989974287270054) (lf 9298023803242437673012) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825608356753915930) (lf 138005219033136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 828744801788035094) (lf 3162371) (lf 3162371))) (node (node (lf 5838659603) (lf 1134999475544096796) (lf 5838659603) (lf 5838659603)) (node (lf 8523358271) (lf 1135039061855010902) (lf 8523358271) (lf 8523358271)) (node (lf 942187) (lf 138005219033192) (lf 942187) (lf 942187)) (node (lf 3473723) (lf 1071947978162110502) (lf 3473723) (lf 3473723))) (node (node (lf 1400995) (lf 9371756724247253647390) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1130533258238197772) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613)) (node (lf 3342703) (lf 1071975465952673872) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 138551552704636) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 1080973873275011116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711205908) (lf 90165322481691) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577781975) (lf 738671709728833556) (lf 16577781975) (lf 16577781975))) (node (node (lf 9961448981879698046982) (lf 131954818441288) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516157) (lf 1135039059573309492) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 107762542051396) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 7305658340891777351716) (lf 3195149) (lf 3195149))) (node (node (lf 3825377289) (lf 7896017197248293535772) (lf 3825377289) (lf 3825377289)) (node (lf 12953559225) (lf 747682759421771784) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 7969660047360073564168) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 118754235842608) (lf 3260743) (lf 3260743))) (node (node (lf 8412526040113757855906) (lf 9371909846634584522782) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118760746287240) (lf 1130511268139532302) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104396091597) (lf 891789696731316236) (lf 139104396091597) (lf 139104396091597)) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1135014320024813612) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579237) (lf 7527082325669036064814) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804653084887) (lf 1130512369261789222) (lf 135804653084887) (lf 135804653084887)) (node (lf 16376332472) (lf 7305793440084505690132) (lf 16376332472) (lf 16376332472))) (node (node (lf 11745353871) (lf 131955758227542) (lf 11745353871) (lf 11745353871)) (node (lf 2056383) (lf 9298122889031309770816) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 1130522267014070342) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 828752498369429540) (lf 3522845) (lf 3522845))) (node (node (lf 10478164980977407000588) (lf 9371846795140289593372) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026932878649893058) (lf 1062934733338279944) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 74773770403848) (lf 16443547813) (lf 16443547813)) (node (lf 3473749) (lf 891820483728162884) (lf 3473749) (lf 3473749))) (node (node (lf 101716168335525) (lf 131953073651758) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 738675560972320788) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203907735783) (lf 8707836057283482812428) (lf 140203907735783) (lf 140203907735783)) (lf 878307490923020316)))) (node (node (node (node (lf 1335429) (lf 810737553727979550) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 1008918477992099916) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040648847) (lf 1130533258775068692) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 8707601871202370748430) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 1144013272338382900) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759972) (lf 9371909855430677545006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729161) (lf 138001997414448) (lf 729161) (lf 729161)) (node (lf 69826975227999) (lf 6125057705276382412822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 434197) (lf 6346391615862070296604) (lf 434197) (lf 434197)) (node (lf 12953559213) (lf 1080981572004003916) (lf 12953559213) (lf 12953559213)) (node (lf 6510338129) (lf 138003205652568) (lf 6510338129) (lf 6510338129)) (node (lf 3359023) (lf 91264834207782) (lf 3359023) (lf 3359023))) (node (node (lf 1581215) (lf 7084324430306089467934) (lf 1581215) (lf 1581215)) (node (lf 57729259987013) (lf 1130504670935449612) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266084) (lf 74773770665992) (lf 197919140266084) (lf 197919140266084)) (node (lf 3178857) (lf 972886377069412422) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409392645) (lf 1144021518340046878) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 9297942734051098345516) (lf 61026184060967) (lf 61026184060967)) (node (lf 712787) (lf 85222218334230) (lf 712787) (lf 712787)) (node (lf 69826975260759) (lf 1107963581578215438) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10537246853) (lf 1135014321366990912) (lf 10537246853) (lf 10537246853)) (node (lf 1107989973884518550) (lf 1080973873811882036) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2056413) (lf 1130512370469748792) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 8707745990788493377558) (lf 3293443) (lf 3293443))) (node (node (lf 10671546515) (lf 7527046286976412385308) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 1144046261780856928) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1130537662727225452) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 891820483057057840) (lf 3408193) (lf 3408193))) (node (node (lf 10773348923200854310916) (lf 1080969474288910366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 1130537656284774412) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845590572) (lf 7231790286609372577804) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162487) (lf 135247849914448) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1006706695) (lf 878297596391964716) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622125) (lf 9298077842039919706156) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 972867689868099620) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 747678908983590932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1215997190170861574) (lf 1144024269602144328) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1007679) (lf 7896107289032050409536) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 107762542248004) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 9076545771971115532324) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275651919880) (lf 9371756723147742019612) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 614467) (lf 828747552714588168) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 7305586267904576503816) (lf 7852597349) (lf 7852597349)) (node (lf 3375437) (lf 7305793459875714990136) (lf 3375437) (lf 3375437))) (node (node (lf 1368103) (lf 1135039058096914462) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 137998239399950) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 828739304229896204) (lf 139104127590573) (lf 139104127590573)) (lf 3506559))) (node (node (node (lf 13355835527) (lf 900815593925050414) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 9371756733043346669614) (lf 64325255864357) (lf 64325255864357)) (node (lf 118211661586583) (lf 1130522264866586662) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 8707745989688981749780) (lf 2072827) (lf 2072827))) (node (node (lf 1155209) (lf 1144031961552699459) (lf 1155209) (lf 1155209)) (node (lf 1400987) (lf 9371954901322555981888) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1130533262130511942) (lf 8523620447) (lf 8523620447)) (node (lf 3473695) (lf 882795693897973796) (lf 3473695) (lf 3473695))) (node (node (lf 10537312397) (lf 8265105201110486532124) (lf 10537312397) (lf 10537312397)) (node (lf 1026932878448541828) (lf 1098963530357309448) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 7969822176946659196936) (lf 7986815079) (lf 7986815079)) (node (lf 3424599) (lf 9002902928456405270596) (lf 3424599) (lf 3424599))) (node (node (lf 101166412513444) (lf 1008905283852566580) (lf 101166412513444) (lf 101166412513444)) (node (lf 100344827939107644646129676) (lf 137998641790996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735727) (lf 9076861010750892507148) (lf 140203907735727) (lf 140203907735727)) (lf 918820090991370268)))) (node (node (node (node (lf 1335431) (lf 900809546275553310) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 131955758006358) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130855441318030) (lf 747682760361295894) (lf 130855441318030) (lf 130855441318030)) (node (lf 2007157) (lf 78070694674446) (lf 2007157) (lf 2007157))) (node (node (lf 24740957888523) (lf 900827140743299136) (lf 24740957888523) (lf 24740957888523)) (node (lf 9002857885867424645268) (lf 1135039059170656302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 138003205521456) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443678910) (lf 738672807629848598) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 810733704834072708) (lf 9371657643955939688476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 9298167931624653324364) (lf 12685058205) (lf 12685058205)) (node (lf 15101305049) (lf 1130534362850115672) (lf 15101305049) (lf 15101305049)) (node (lf 3309873) (lf 882796791798988838) (lf 3309873) (lf 3309873))) (node (node (lf 1843393) (lf 9371720695450234617886) (lf 1843393) (lf 1843393)) (node (lf 44535120453641) (lf 1130512367516958732) (lf 44535120453641) (lf 44535120453641)) (node (lf 197919140249672) (lf 972852293282758664) (lf 197919140249672) (lf 197919140249672)) (node (lf 3309929) (lf 1107994367903793222) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 105564391891008) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 1080962878158569516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1089988771729391762) (lf 1071941933532561430) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1684411689229664342) (lf 6051207677487115059220) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 13758603405) (lf 918844280247222307) (lf 13758603405) (lf 13758603405)) (node (lf 12953526453) (lf 9298077846437966217268) (lf 12953526453) (lf 12953526453)) (node (lf 2056415) (lf 138001058168888) (lf 2056415) (lf 2056415)) (node (lf 3449251) (lf 972859988790345750) (lf 3449251) (lf 3449251))) (node (node (lf 14429642887) (lf 9297933718055750565916) (lf 14429642887) (lf 14429642887)) (node (lf 1564831) (lf 698134917183275016) (lf 1564831) (lf 1564831)) (node (lf 1925351) (lf 7969624018563054534664) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 108857020432432) (lf 3178821) (lf 3178821))) (node (node (lf 125905692598437) (lf 8265042151815214858270) (lf 125905692598437) (lf 125905692598437)) (node (lf 110514274869385) (lf 738668406630473742) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 738667307924226060) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342711) (lf 9076861052532334362712) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1543626759) (lf 918828892922937388) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 9371909854331165917228) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 1062939682415673380) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577896633) (lf 81369229557780) (lf 16577896633) (lf 16577896633))) (node (node (lf 11745353871) (lf 1008918479804039244) (lf 11745353871) (lf 11745353871)) (node (lf 1564861) (lf 9371846814931498893376) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1071964473856475204) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 90165322580004) (lf 3408153) (lf 3408153))) (node (node (lf 237595) (lf 8265006121918684200988) (lf 237595) (lf 237595)) (node (lf 1663171) (lf 891797947497889800) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 738665111048454152) (lf 7315693605) (lf 7315693605)) (node (lf 3178833) (lf 891813886658396216) (lf 3178833) (lf 3178833))) (node (node (lf 1324114368157466630) (lf 900814494748966956) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1679437) (lf 137998239596558) (lf 1679437) (lf 1679437)) (node (lf 8855504637150434525356) (lf 882782499758440460) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 107213659275292))) (node (node (node (lf 1122313) (lf 1008913530592428078) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 1080969475362652206) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 1130533259983028262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 891794097059708948) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 131956429316192) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 7896125307828606435400) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 118757658394704) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 8707755005684329529380) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 1080987066340999196) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 698136016963354636) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 7969876220142187741192) (lf 7449927751) (lf 7449927751)) (node (lf 3440987) (lf 1062957271447371844) (lf 3440987) (lf 3440987))) (node (node (lf 101166412497032) (lf 918839888374759488) (lf 101166412497032) (lf 101166412497032)) (node (lf 121509793800333) (lf 882790749048438804) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 7969660050658608447502) (lf 17114718439) (lf 17114718439)) (lf 1008892084880957468))))) (node (node (node (node (node (lf 155653) (lf 1134996726765027356) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1144019869743693888) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464460) (lf 137998642053140) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175186156) (lf 738668407435853838) (lf 16175186156) (lf 16175186156))) (node (node (lf 11342520453) (lf 900818892459933748) (lf 11342520453) (lf 11342520453)) (node (lf 101716973625493) (lf 9298059828740921819182) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1107976778201088038) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 1071938082557263892) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7748434236364146507923) (lf 138554572243011) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074925) (lf 9371909869724328706120) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 138004547862608) (lf 17114587351) (lf 17114587351)) (node (lf 3227943) (lf 1071946878650286116) (lf 3227943) (lf 3227943))) (node (node (lf 10671546511) (lf 9372080982320913285148) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 1130485979237498892) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 891787498379329544) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 8781623064364780814404) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 1008913529518686238) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 1144037461929738336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256791060552) (lf 891797948437413910) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 7969876223440722624526) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887652997285959254020) (lf 963877535526600768) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12013854871) (lf 7896071253637961613364) (lf 12013854871) (lf 12013854871)) (node (lf 778323) (lf 134150821412912) (lf 778323) (lf 778323)) (node (lf 8523849793) (lf 82468741185558) (lf 8523849793) (lf 8523849793))) (node (node (lf 98966516703364) (lf 963862689703706652) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564735) (lf 1080987070233313366) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 134150821412968) (lf 942183) (lf 942183)) (node (lf 3211577) (lf 91266445082662) (lf 3211577) (lf 3211577))) (node (node (lf 417827) (lf 7084360459103108497438) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 85221547245580) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 1098953083654569992) (lf 16040943819) (lf 16040943819)) (node (lf 3162479) (lf 9076861042636729712710) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000375941) (lf 123158389915744) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 9298023798844391161900) (lf 131404458746023) (lf 131404458746023)) (node (lf 7852302357) (lf 882795697320525860) (lf 7852302357) (lf 7852302357)) (node (lf 17114783975) (lf 675621314945531924) (lf 17114783975) (lf 17114783975))) (node (node (lf 1171471) (lf 963880284506996808) (lf 1171471) (lf 1171471)) (node (lf 12953526453) (lf 1080987067951611956) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 891820488761327684) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 9076861016248450646038) (lf 3227913) (lf 3227913))) (node (node (lf 3825393673) (lf 9371729701549977747484) (lf 3825393673) (lf 3825393673)) (node (lf 1581121) (lf 1130485978969063432) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 7231790284410349322248) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 129749620490288) (lf 3162439) (lf 3162439))) (node (node (lf 125906229502117) (lf 9298077834343338311710) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514207752328) (lf 1130494775464869902) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091621) (lf 738667311682322444) (lf 139104396091621) (lf 139104396091621)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 131952938606636) (lf 4765048839) (lf 4765048839)) (node (lf 1466515) (lf 1144046258291195948) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 882796796832153638) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306548920) (lf 7969822183543728963604) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 96217938911367) (lf 1008923970718318659) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564851) (lf 9371864829330008408128) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130538759554515012) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 1098968476816900132) (lf 3440925) (lf 3440925))) (node (node (lf 1269899) (lf 8265042150715703230492) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 1130522262853320712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 747672311913824264) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 972878681561825336) (lf 3375445) (lf 3375445))) (node (node (lf 11745419399) (lf 900815594260594734) (lf 11745419399) (lf 11745419399)) (node (lf 59928820162629) (lf 1130537656418992142) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 76972793921548) (lf 140203907735787) (lf 140203907735787)) (lf 810733699330375708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144000075715338268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 131954818482248) (lf 1417261) (lf 1417261)) (node (lf 13624729743) (lf 85222084116500) (lf 13624729743) (lf 13624729743)) (node (lf 1974508) (lf 738668409583337486) (lf 1974508) (lf 1974508))) (node (node (lf 900812293645844612) (lf 1135006073083625524) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460757) (lf 9371864819434403758126) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 107762541953072) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 1062930883168501780) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946329107) (lf 1144052852273938467) (lf 1946329107) (lf 1946329107)) (node (lf 8389107757) (lf 1135039060915486792) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 135250333057104) (lf 17114587295) (lf 17114587295)) (node (lf 3375405) (lf 1071946878650482724) (lf 3375405) (lf 3375405))) (node (node (lf 1302685) (lf 1134999475678314526) (lf 1302685) (lf 1302685)) (node (lf 1646665) (lf 85221546786828) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9002902895471056437256) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 1107993268392362052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 1134993975838007326) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 7084333445201925619756) (lf 1433647) (lf 1433647)) (node (lf 184724396580936) (lf 972862741730230294) (lf 184724396580936) (lf 184724396580936)) (node (lf 139104664461493) (lf 78072305549326) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537246859) (lf 131954483134528) (lf 10537246859) (lf 10537246859)) (node (lf 1107989974287270038) (lf 9371810779537410097204) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827037) (lf 882806692436803640) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 2080563207) (lf 1144006674798854172) (lf 2080563207) (lf 2080563207)) (node (lf 4228243487) (lf 1144046261109768278) (lf 4228243487) (lf 4228243487)) (node (lf 942115) (lf 1071986464089030764) (lf 942115) (lf 942115)) (node (lf 3506491) (lf 9076861025044543668262) (lf 3506491) (lf 3506491))) (node (node (lf 1466531) (lf 7379562407478526738462) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1071941932861472780) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 639588118269378572) (lf 68726792478765) (lf 68726792478765)) (node (lf 3482023) (lf 1108004263508508752) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 139649252352126) (lf 13221666949) (lf 13221666949)) (node (lf 1071952929991475342) (lf 9371846803936382615596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308436063285182484) (lf 90170356006948) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2023655) (lf 7231871355800711905300) (lf 2023655) (lf 2023655))) (node (node (lf 1215988393071165446) (lf 131954817695811) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1007677) (lf 1144046258828066868) (lf 1007677) (lf 1007677)) (node (lf 794717) (lf 138001863278660) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 747687703466000420) (lf 3244301) (lf 3244301))) (node (node (lf 5972860937) (lf 8264952078723155656732) (lf 5972860937) (lf 5972860937)) (node (lf 106115624304824) (lf 1130494775062216712) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 666607518621007880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 1098997064119550000) (lf 3293511) (lf 3293511))) (node (node (lf 8412490009117514285188) (lf 1080987066475216926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 891797947900542990) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 76971183046668) (lf 139104396091565) (lf 139104396091565)) (lf 3539325))) (node (node (node (lf 13355786375) (lf 1144008874291871788) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579221) (lf 8264952088618760306734) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610110881943) (lf 91269867634726) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056315) (lf 882786896194338836) (lf 2056315) (lf 2056315))) (node (node (lf 9597722761) (lf 1135024764781297750) (lf 9597722761) (lf 9597722761)) (node (lf 1466539) (lf 9371909865326282195008) (lf 1466539) (lf 1466539)) (node (lf 1135030266232406172) (lf 108862053875782) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3359007) (lf 7305793448880598712356) (lf 3359007) (lf 3359007))) (node (node (lf 10478164998020038606868) (lf 1080976071224557596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 918844288368394372) (lf 1130533257969762312) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369543845) (lf 7231952413996934955016) (lf 15369543845) (lf 15369543845)) (node (lf 3539285) (lf 7969885260326791331908) (lf 3539285) (lf 3539285))) (node (node (lf 92919941079177) (lf 1144009974139043886) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 747682760227078164) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 1062926485121990668) (lf 16175194343) (lf 16175194343)) (lf 900805692213190684)))) (node (node (node (node (lf 1597573) (lf 864780749256523806) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 131955086917708) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845455) (lf 1071941933398343700) (lf 16040845455) (lf 16040845455)) (node (lf 16443662547) (lf 9002749776382260445198) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 1144013269854871604) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424759956) (lf 1080987067548958766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 10402529328) (lf 6510288969) (lf 6510288969)) (node (lf 69826975227967) (lf 738672805482364950) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3557007381) (lf 7084261378811794538524) (lf 3557007381) (lf 3557007381)) (node (lf 12953559197) (lf 9298122895628379537484) (lf 12953559197) (lf 12953559197)) (node (lf 6510288977) (lf 1062968269717995608) (lf 6510288977) (lf 6510288977)) (node (lf 3457327) (lf 828753596270444582) (lf 3457327) (lf 3457327))) (node (node (lf 1843359) (lf 7527046288075924013086) (lf 1843359) (lf 1843359)) (node (lf 40136939708425) (lf 882790748511567884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 1062924286098538504) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3211625) (lf 108858631127110) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483134469) (lf 94569275613228) (lf 2483134469) (lf 2483134469)) (node (lf 34637904994319) (lf 9371729710346070769708) (lf 34637904994319) (lf 34637904994319)) (node (lf 16309215443) (lf 137998776467478) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162455) (lf 972855591817641998) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11610988677) (lf 1144019869408149568) (lf 11610988677) (lf 11610988677)) (node (lf 1515577) (lf 9298059832039456702516) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 101165472284728) (lf 1810587) (lf 1810587)) (node (lf 3318163) (lf 891795194960723990) (lf 3318163) (lf 3318163))) (node (node (lf 14429642899) (lf 7895981168451274506268) (lf 14429642899) (lf 14429642899)) (node (lf 12953575599) (lf 9372081019704308629600) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1108015261108060268) (lf 1990885) (lf 1990885)) (node (lf 3440961) (lf 107757508788272) (lf 3440961) (lf 3440961))) (node (node (lf 10773348927598900822020) (lf 9298023791147809767454) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745161) (lf 698139315632504846) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429720636300764741676) (lf 666609717644263436) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3228023) (lf 1108015258624950352) (lf 3228023) (lf 3228023)))) (node (node (node (lf 1543577607) (lf 864785690951942188) (lf 1543577607) (lf 1543577607)) (node (lf 167129056133164) (lf 9371864818334892130348) (lf 167129056133164) (lf 167129056133164)) (node (lf 65426915254343) (lf 90166933094427) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 9002758786880050085908) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671480971) (lf 963882476215304259) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 8265042170506912530496) (lf 417835) (lf 417835)) (node (lf 761933) (lf 138001863475268) (lf 761933) (lf 761933)) (node (lf 3293455) (lf 828752495148138532) (lf 3293455) (lf 3293455))) (node (node (lf 1261056277933637652) (lf 7379562406379015110684) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 680003) (lf 1130504670667014152) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 675614716265152520) (lf 7047258181) (lf 7047258181)) (node (lf 3391821) (lf 882806687403638840) (lf 3391821) (lf 3391821))) (node (node (lf 1324083581831888902) (lf 1144046257351671838) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1925323) (lf 972862741193359374) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 7305793435686459179020) (lf 139104127393965) (lf 139104127393965)) (lf 734173611149213724))) (node (node (node (lf 11208417415) (lf 918829992434565166) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 7379562416274619760686) (lf 64325255864341) (lf 64325255864341)) (node (lf 122609976533143) (lf 91269867831334) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 8781532965983954173972) (lf 2089211) (lf 2089211))) (node (node (lf 9530605704) (lf 1144031966183538774) (lf 9530605704) (lf 9530605704)) (node (lf 2056363) (lf 1135039060378615872) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 1071965573368102982) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 891802891542118436) (lf 3490079) (lf 3490079))) (node (node (lf 12684861589) (lf 1080981568782778396) (lf 12684861589) (lf 12684861589)) (node (lf 1630279) (lf 1130537656016338952) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 828737105206640648) (lf 7047274567) (lf 7047274567)) (node (lf 3539287) (lf 9076689904751377694788) (lf 3539287) (lf 3539287))) (node (node (lf 92919873962120) (lf 1135006073419169844) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886871749) (lf 828747553519894548) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 6051198666989325418510) (lf 16175194287) (lf 16175194287)) (lf 918841536836894748)))) (node (node (node (node (lf 1597575) (lf 900806791725080606) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 1135024765116842070) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130856783528078) (lf 1130494776001740822) (lf 130856783528078) (lf 130856783528078)) (node (lf 8389566517) (lf 828740402130911246) (lf 8389566517) (lf 8389566517))) (node (node (lf 42333143932939) (lf 918839882200670272) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416606375) (lf 1144046258425413678) (lf 12416606375) (lf 12416606375)) (node (lf 15101272265) (lf 10402725936) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443547838) (lf 738672809240461334) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 85771907383428) (lf 810740302372831260) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091061) (lf 9371954907919625748556) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095064) (lf 129752774836328) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195187) (lf 7969876236634862157862) (lf 3195187) (lf 3195187))) (node (node (lf 123158188507292) (lf 7084333437505344225310) (lf 123158188507292) (lf 123158188507292)) (node (lf 57730333745223) (lf 85221547048972) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 8707836055084459556872) (lf 7449976939) (lf 7449976939)) (node (lf 3342697) (lf 972886378143219782) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9463472261) (lf 107215269986368) (lf 9463472261) (lf 9463472261)) (node (lf 91277957880799342247591950) (lf 9297969755648862617644) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7852417093) (lf 1098963531296833558) (lf 7852417093) (lf 7852417093)) (node (lf 1684415537855905878) (lf 7231799298206673846292) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 13758734477) (lf 918844280247222339) (lf 13758734477) (lf 13758734477)) (node (lf 12416622761) (lf 9371864822732938641460) (lf 12416622761) (lf 12416622761)) (node (lf 1826971) (lf 1062950677531951160) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 82470352060438) (lf 3514795) (lf 3514795))) (node (node (lf 963857191810515078) (lf 9371720694350722990108) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2089151) (lf 1130480481410842632) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 630578721601978376) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 108858631045168) (lf 3195205) (lf 3195205))) (node (node (lf 99517145063557) (lf 1080973872335487006) (lf 99517145063557) (lf 99517145063557)) (node (lf 119310502125705) (lf 738675560569667598) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873069) (lf 7231862344203410636812) (lf 132507057873069) (lf 132507057873069)) (node (lf 3449251) (lf 1071986461069115496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 918841537910636588) (lf 2617368583) (lf 2617368583)) (node (lf 11289920812058490978322) (lf 1080987067414741036) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577667257) (lf 972858889278455828) (lf 16577667257) (lf 16577667257))) (node (node (lf 1302671) (lf 1135019264605519939) (lf 1302671) (lf 1302671)) (node (lf 1548467) (lf 7896125303430559924288) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1130534361507938372) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 972867685371478052) (lf 3424537) (lf 3424537))) (node (node (lf 253979) (lf 1080969474154692636) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 1130512367248523272) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 7969732104954111623176) (lf 7852564549) (lf 7852564549)) (node (lf 3211601) (lf 891813888269008952) (lf 3211601) (lf 3211601))) (node (node (lf 11745435815) (lf 918828893258481708) (lf 11745435815) (lf 11745435815)) (node (lf 44535388921925) (lf 1062934733740933134) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298226494919463764140) (lf 9076680866765797359628) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 774704902311346204))) (node (node (node (lf 4899020807) (lf 1144021519413788718) (lf 4899020807) (lf 4899020807)) (node (lf 93091568025196665124454420) (lf 9298023799943902789678) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 1071947981182058534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566573) (lf 8707754996888236507156) (lf 8389566573) (lf 8389566573))) (node (node (lf 12013707411) (lf 1135030259721961539) (lf 12013707411) (lf 12013707411)) (node (lf 4362575925) (lf 1080976074177347656) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 138003205521488) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 9002902910864219226148) (lf 3227941) (lf 3227941))) (node (node (lf 10551816850382935736334) (lf 9298167905236374257692) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 98531217821732469624815622) (lf 1130481581190922252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 882780300735184904) (lf 7449927719) (lf 7449927719)) (node (lf 3473755) (lf 1098986069003206724) (lf 3473755) (lf 3473755))) (node (node (lf 3154485291) (lf 963875884648546368) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 1130511268542185492) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 666610817155891214) (lf 16040911023) (lf 16040911023)) (lf 1008913529384468508))))) (node (node (node (node (node (lf 286725) (lf 1134992876326379548) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 918844286421270600) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 972862741596012564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175186156) (lf 6789140487533087719438) (lf 16175186156) (lf 16175186156))) (node (node (lf 13490004101) (lf 963869287243235380) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 9371846805035894243374) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 1130538757541249062) (lf 6510288983) (lf 6510288983)) (node (lf 1139548161054703804) (lf 1107966880113098772) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1220629) (lf 138554572824700) (lf 1220629) (lf 1220629)) (node (lf 4094074909) (lf 1080987069293789256) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 130852286480464) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 1098968476817162276) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 900812295054622750) (lf 12819095703) (lf 12819095703)) (node (lf 15503909063) (lf 738675560435449868) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 7969885227341442498568) (lf 16040911047) (lf 16040911047)) (node (lf 3408225) (lf 1062957271447568452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 131951999082526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 138554572603516) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791060552) (lf 1130512368188047382) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980549861) (lf 882783599270068238) (lf 16980549861) (lf 16980549861))) (node (node (lf 9887797112474035109892) (lf 1008911876090257472) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16577257623) (lf 8265006135112823734324) (lf 16577257623) (lf 16577257623)) (node (lf 778315) (lf 138005084799024) (lf 778315) (lf 778315)) (node (lf 8523620417) (lf 7305739397988488773654) (lf 8523620417) (lf 8523620417))) (node (node (lf 1237015) (lf 1008898685977493532) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 9298167937122211463254) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 138005084799080) (lf 843843) (lf 843843)) (node (lf 3359035) (lf 1071947978161913894) (lf 3359035) (lf 3359035))) (node (node (lf 1351843) (lf 1080962877219045406) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 137998105378828) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1107960283043528712) (lf 16040943787) (lf 16040943787)) (node (lf 3244399) (lf 118754235842640) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074117765) (lf 138549740724348) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 9371810775139363586092) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711205956) (lf 891802896575283236) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 17114783959) (lf 7305649324896429572116) (lf 17114783959) (lf 17114783959))) (node (node (lf 25840603750411) (lf 1008916274136809539) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622761) (lf 9298167918430513791028) (lf 12416622761) (lf 12416622761)) (node (lf 1663131) (lf 1130512371275055172) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 747687701318516772) (lf 3293449) (lf 3293449))) (node (node (lf 5972877321) (lf 7084360458003596869660) (lf 5972877321) (lf 5972877321)) (node (lf 4362543153) (lf 738675560167014408) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 7305577260705321746440) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 130849266335792) (lf 3211591) (lf 3211591))) (node (node (lf 125906229436549) (lf 9371864810638310735902) (lf 125906229436549) (lf 125906229436549)) (node (lf 972888033719779464) (lf 85221681004558) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 747674509326467084) (lf 132507057823949) (lf 132507057823949)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 131954482970668) (lf 9597689991) (lf 9597689991)) (node (lf 1990835) (lf 9372080991117006307372) (lf 1990835) (lf 1990835)) (node (lf 119311441748119) (lf 1130511269750145062) (lf 119311441748119) (lf 119311441748119)) (node (lf 135256306548920) (lf 828743702276407316) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10671480967) (lf 1008923977362178134) (lf 10671480967) (lf 10671480967)) (node (lf 1564843) (lf 8265105220901695832128) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 108862053679174) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 7305739405685070168100) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 1080973872201269276) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 85221278810120) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 828737101985349640) (lf 15906676901) (lf 15906676901)) (node (lf 3391829) (lf 8781623057767711047736) (lf 3391829) (lf 3391829))) (node (node (lf 15503581351) (lf 918829992770109486) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 698140415546802196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 1062926485121794060) (lf 16175194347) (lf 16175194347)) (lf 864780749122306076)))) (node (node (node (node (lf 1106053) (lf 1144021518205829148) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 1135017068535447624) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845511) (lf 137998642249748) (lf 16040845511) (lf 16040845511)) (node (lf 1990771) (lf 7969732108252646506510) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 1135006070465912884) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 1080981569990737966) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 138001863180336) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 1071938082557460500) (lf 2089087) (lf 2089087))) (node (node (lf 3557007381) (lf 1144052852273938499) (lf 3557007381) (lf 3557007381)) (node (lf 8389107741) (lf 1144046260170244168) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 138005219033168) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 1107975676206317604) (lf 3391789) (lf 3391789))) (node (node (lf 12953313437) (lf 1144006674933071902) (lf 12953313437) (lf 12953313437)) (node (lf 44535120453701) (lf 137998104920076) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 9076689871766028861448) (lf 15503777959) (lf 15503777959)) (node (lf 3539297) (lf 8781713136357328388164) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483101701) (lf 1135014319085289502) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 7527055302971760164908) (lf 26941189349391) (lf 26941189349391)) (node (lf 1513262256791060552) (lf 972859991139221526) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135041812513980596) (lf 1071934784022380558) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11610988683) (lf 1135012670153392192) (lf 11610988683) (lf 11610988683)) (node (lf 1107986675349635222) (lf 7527172400960118521908) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810643) (lf 1130511270958104632) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 882787995705966614) (lf 3219847) (lf 3219847))) (node (node (lf 5838725143) (lf 6641602571436743295004) (lf 5838725143) (lf 5838725143)) (node (lf 8523341871) (lf 9372081014206750490710) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 101160438923312) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 7527136360068471586846) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1130534357749841932) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792233005) (lf 639588119879991308) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195253) (lf 129749620686928) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13221798021) (lf 139651064332414) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260750) (lf 8265060173910305767468) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262308438036) (lf 90168208523300) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023639) (lf 747678907372978196) (lf 2023639) (lf 2023639))) (node (node (lf 1215997189164187654) (lf 1135017070347386952) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516147) (lf 9372080995515052818484) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 972885282054144068) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 7969741127546529169444) (lf 3162383) (lf 3162383))) (node (node (lf 5973155861) (lf 1080962877084827676) (lf 5973155861) (lf 5973155861)) (node (lf 565315) (lf 85221278351368) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9002677715489687502856) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 130849266532400) (lf 3342663) (lf 3342663))) (node (node (lf 8412526037914533249156) (lf 9298167906335885885470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679563) (lf 1130512367651176462) (lf 1679563) (lf 1679563)) (node (lf 132507057627309) (lf 76972793659404) (lf 132507057627309) (lf 132507057627309)) (lf 3359103))) (node (node (node (lf 10134610055) (lf 1144008871808360492) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412517) (lf 1080962878292787246) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415303) (lf 137999850012710) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 7969876226739257507860) (lf 1024123) (lf 1024123))) (node (node (lf 1171597) (lf 1135024762163740739) (lf 1171597) (lf 1171597)) (node (lf 1466523) (lf 1080987068756918336) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 138001997692998) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 882795692287361060) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020038606860) (lf 9298077833243826683932) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412634141899923931268) (lf 1071941932593037320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 7305739390291907379208) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 891820485338775620) (lf 3359063) (lf 3359063))) (node (node (lf 101716168335497) (lf 900818892795478068) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 1130494775867523092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192058031) (lf 1071933684510949388) (lf 132507192058031) (lf 132507192058031)) (lf 900805692213452828)))) (node (node (node (node (lf 1138823) (lf 864777994370547742) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 1135019267558703180) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130856783528134) (lf 1130537656821645332) (lf 130856783528134) (lf 130856783528134)) (node (lf 16577880275) (lf 9076536752677232869390) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 900825489529700416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 9298167915131978907694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 16844980272) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457101795695841518534718) (lf 7231862349700968775702) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99516339626131) (lf 1080950782456741916) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980123837) (lf 9371909871923351961676) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 1130533263338471512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 7969822193439333613606) (lf 3178801) (lf 3178801))) (node (node (lf 1581213) (lf 1080958479172468766) (lf 1581213) (lf 1581213)) (node (lf 48933703852103) (lf 1130511268005314572) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 1098953083654373384) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3228009) (lf 1062958370958999622) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630618117) (lf 107213927809068) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060943) (lf 7084360466799689891884) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 1062934734277804054) (lf 14430134419) (lf 14430134419)) (node (lf 1684415537856004198) (lf 1071934784022577166) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 13758472325) (lf 1144019866924638272) (lf 13758472325) (lf 13758472325)) (node (lf 4362543157) (lf 9371846808334429126708) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 138001057972280) (lf 1827027) (lf 1827027)) (node (lf 3326211) (lf 891795196571336726) (lf 3326211) (lf 3326211))) (node (node (lf 10671546503) (lf 8264916049926136627228) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 1144052859924365436) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 1130538762238869612) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 972885277557686320) (lf 3522881) (lf 3522881))) (node (node (lf 99517413531813) (lf 9371810767442782191646) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135164195684672269221896) (lf 666610818430959630) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788191944442740780) (lf 675616916899020812) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3252619) (lf 1062968266563846232) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 878307491996762156) (lf 2617319431) (lf 2617319431)) (node (lf 167130062790702) (lf 1080981569856520236) (lf 167130062790702) (lf 167130062790702)) (node (lf 48934106488855) (lf 90170356203556) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 828743699055116308) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171595) (lf 1008918477656555596) (lf 1171595) (lf 1171595)) (node (lf 1007667) (lf 1080973874617188416) (lf 1007667) (lf 1007667)) (node (lf 1024093) (lf 1062957274601717828) (lf 1024093) (lf 1024093)) (node (lf 3326223) (lf 882795691481890852) (lf 3326223) (lf 3326223))) (node (node (lf 1261056277933637640) (lf 7527136358968959959068) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1614019) (lf 882790748243132424) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 675614717875765256) (lf 7047258149) (lf 7047258149)) (node (lf 3440973) (lf 7969876246530466807864) (lf 3440973) (lf 3440973))) (node (node (lf 1324114368627269666) (lf 9372080983420424912926) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1663115) (lf 1130522263255973902) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167116) (lf 882782498147827724) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 711654507528044572))) (node (node (node (lf 13355901063) (lf 918841538044854318) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 7527136368864564609070) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 137999850209318) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 9076680871163843870740) (lf 2056435) (lf 2056435))) (node (node (lf 1204243) (lf 131956429054048) (lf 1204243) (lf 1204243)) (node (lf 2056347) (lf 1144046259633373248) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 1130534361642156102) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 7969885242734605287460) (lf 3522847) (lf 3522847))) (node (node (lf 14832345237) (lf 9298122869240100470812) (lf 14832345237) (lf 14832345237)) (node (lf 12027736550504451858498) (lf 1107970729612066824) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535)) (node (lf 3359067) (lf 972885277557784644) (lf 3359067) (lf 3359067))) (node (node (lf 828755251310133384) (lf 1144013272673927220) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713566560397) (lf 1130504671472320532) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718443) (lf 6789068429939049660430) (lf 17114718443) (lf 17114718443)) (lf 963859940924637212)))) (node (node (node (node (lf 1204363) (lf 900827138461597726) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1144031964371599446) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 85222217875478) (lf 130856783495310) (lf 130856783495310)) (node (lf 13724936101522781798452) (lf 828740403741523982) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 42333143932933) (lf 918841539252813888) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416508055) (lf 9372080992216517935150) (lf 12416508055) (lf 12416508055)) (node (lf 123159866687688) (lf 16845176880) (lf 123159866687688) (lf 123159866687688)) (node (lf 1148555359906676926) (lf 8781388851895389683734) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 98966516703378) (lf 864783497901375516) (lf 98966516703378) (lf 98966516703378)) (node (lf 12684992669) (lf 1135039061183922252) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 138004547862632) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 882796793409601574) (lf 3391797) (lf 3391797))) (node (node (lf 303139) (lf 7379481342685233922078) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 137998105182220) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 8781623031379431981064) (lf 16040960235) (lf 16040960235)) (node (lf 3195245) (lf 1062958370959196230) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10000343173) (lf 109962438402120) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943850287122137102) (lf 9371756731943835041836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852466245) (lf 747687708499165220) (lf 7852466245) (lf 7852466245)) (node (lf 17114783987) (lf 7305586274501646270484) (lf 17114783987) (lf 17114783987))) (node (node (lf 112710479093893) (lf 918844288233209928) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515701) (lf 1080981570393391156) (lf 1515701) (lf 1515701)) (node (lf 1728715) (lf 1130533261190987832) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 1062931982679932950) (lf 3547567) (lf 3547567))) (node (node (lf 1543675913) (lf 7084333436405832597532) (lf 1543675913) (lf 1543675913)) (node (lf 12819226783) (lf 698136016694919176) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 639585920856735752) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 1062958370958917680) (lf 3227973) (lf 3227973))) (node (node (lf 125906229469349) (lf 9298059819944828796958) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502109321) (lf 738668412469018638) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 7305649320498383061004) (lf 139104127639757) (lf 139104127639757)) (node (lf 3187075) (lf 1108015258624950376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 1008900880973979692) (lf 4764852231) (lf 4764852231)) (node (lf 1482931) (lf 9298167914032467279916) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151174) (lf 91269867372582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443449529) (lf 81370840170516) (lf 16443449529) (lf 16443449529))) (node (node (lf 1433743) (lf 1135019269370642508) (lf 1433743) (lf 1433743)) (node (lf 1548459) (lf 8265060184905422045248) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 1098986071620747332) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 90166933192740) (lf 3490073) (lf 3490073))) (node (node (lf 1286299) (lf 9298023790048298139676) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 85221278613512) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 7231871349203642138632) (lf 7852564517) (lf 7852564517)) (node (lf 3244369) (lf 972878680488017976) (lf 3244369) (lf 3244369))) (node (node (lf 127005338443943) (lf 1008900885806055468) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921869) (lf 1130533258372415502) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 891789697402585100) (lf 1957999) (lf 1957999)) (lf 783715955829489692))) (node (node (node (lf 1188989884648439812) (lf 864790095440904244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593222676) (lf 9371810776238875213870) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 1130534359494672422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566525) (lf 972858889278717972) (lf 8389566525) (lf 8389566525))) (node (node (lf 14161191059) (lf 1135030264486920288) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 8265105225299742343240) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 10402725968) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 972867685371740196) (lf 3309861) (lf 3309861))) (node (node (lf 10551960965571011592206) (lf 9371954881531346681884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027736550504384708614) (lf 698139315498287116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 8707745983091911983112) (lf 7986798663) (lf 7986798663)) (node (lf 3490139) (lf 1107993268392165444) (lf 3490139) (lf 3490139))) (node (node (lf 11745468587) (lf 1008911880922333248) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472097464516) (lf 891797948303196180) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718383) (lf 6051207674188580175886) (lf 17114718383) (lf 17114718383)) (lf 131952335355932))))) (node (node (node (node (node (lf 90119) (lf 1135014318951071772) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 963880282695057480) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097415308) (lf 972858891627593748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175186156) (lf 7231862345302922264590) (lf 16175186156) (lf 16175186156))) (node (node (lf 110512261111941) (lf 1008913530995081268) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702591025301) (lf 1080976072432517166) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 101165472088112) (lf 5973401673) (lf 5973401673)) (node (lf 1139548161054572732) (lf 972858890352525332) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1946329107) (lf 139654083887171) (lf 1946329107) (lf 1946329107)) (node (lf 8389107765) (lf 9298167929425630068808) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 138004682096720) (lf 2089183) (lf 2089183)) (node (lf 3309863) (lf 1107975676206120996) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 1008898686111711262) (lf 14966579351) (lf 14966579351)) (node (lf 14430036103) (lf 747682759690207244) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 891787499989942280) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 1071964470836527172) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 131954482855966) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 139654084231294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 184723389907016) (lf 85222218137622) (lf 184723389907016) (lf 184723389907016)) (node (lf 16980549813) (lf 891790796914212878) (lf 16980549813) (lf 16980549813))) (node (node (lf 9887797121270128132100) (lf 1008913531800387648) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 855785096216887446) (lf 1080969475765305396) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 680011) (lf 135250333057072) (lf 680011) (lf 680011)) (node (lf 8389402689) (lf 828744800177422358) (lf 8389402689) (lf 8389402689))) (node (node (lf 2080563219) (lf 131952670900252) (lf 2080563219) (lf 2080563219)) (node (lf 4362592287) (lf 9371954913417183887446) (lf 4362592287) (lf 4362592287)) (node (lf 843811) (lf 135250333057128) (lf 843811) (lf 843811)) (node (lf 3391803) (lf 972868785957175334) (lf 3391803) (lf 3391803))) (node (node (lf 1368227) (lf 9297969747952281223198) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 1062934733606715404) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224444023324234301610) (lf 9076861008551869251592) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3285391) (lf 1062968266563715152) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 138549740404803) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 7527172396562072010796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544200349672228290580) (lf 1130512369127571492) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2089207) (lf 738671708118220820) (lf 2089207) (lf 2089207))) (node (node (lf 25840603750407) (lf 1008916280780783688) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953526441) (lf 9371954894725486215220) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956932425629850) (lf 107757508788251) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 7231871364596804927524) (lf 3326217) (lf 3326217))) (node (node (lf 5973155863) (lf 7379508363183486566428) (lf 5973155863) (lf 5973155863)) (node (lf 11806208975238779568176) (lf 1130493675550572552) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 666607517010395144) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 134148203872304) (lf 3227975) (lf 3227975))) (node (node (lf 6641602578041397330052) (lf 9298122870339612098590) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118760746303624) (lf 882790748645785614) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057823917) (lf 747674510937079820) (lf 132507057823917) (lf 132507057823917)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 1135001675037114412) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 891803996086911014) (lf 122610110881991) (lf 122610110881991)) (node (lf 16510550200) (lf 9002839851673342902292) (lf 16510550200) (lf 16510550200))) (node (node (lf 11745222791) (lf 131955757334595) (lf 11745222791) (lf 11745222791)) (node (lf 1564827) (lf 1080981571198697536) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 138001997496390) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 828752496758816804) (lf 3490077) (lf 3490077))) (node (node (lf 33537050976269) (lf 9298059818845317169180) (lf 33537050976269) (lf 33537050976269)) (node (lf 112713432342661) (lf 137997836943368) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 972852292208689160) (lf 16443547845) (lf 16443547845)) (node (lf 3424597) (lf 9076861034940148318264) (lf 3424597) (lf 3424597))) (node (node (lf 8486285992611741450374) (lf 1008901985317683246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 675621316220600340) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 972854492306014220) (lf 132507192090799) (lf 132507192090799)) (lf 864776894858919964)))) (node (node (node (node (lf 1204357) (lf 774706001822973982) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 1144024267790205000) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966907023) (lf 1062934734143586324) (lf 14966907023) (lf 14966907023)) (node (lf 7986913395) (lf 738668411193950222) (lf 7986913395) (lf 7986913395))) (node (node (lf 1006739467) (lf 1135014320561684532) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 9298122879135705120814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794713) (lf 108862053597232) (lf 794713) (lf 794713)) (node (lf 8523800687) (lf 9076861015148939018260) (lf 8523800687) (lf 8523800687))) (node (node (lf 237589) (lf 1144052856904466556) (lf 237589) (lf 237589)) (node (lf 12953559221) (lf 9372081006510169096264) (lf 12953559221) (lf 12953559221)) (node (lf 6510338137) (lf 118757658525784) (lf 6510338137) (lf 6510338137)) (node (lf 3457325) (lf 9076861023945032040484) (lf 3457325) (lf 3457325))) (node (node (lf 15100797085) (lf 6641602572536254922782) (lf 15100797085) (lf 15100797085)) (node (lf 48933166964805) (lf 828747552983023628) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353597059760200) (lf 972852292208951304) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3195235) (lf 9076861041537218084932) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 1144001175226966046) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 1080959579623637036) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1130522263792844822) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098956382189256718) (lf 2023543) (lf 2023543))) (node (node (lf 13758472331) (lf 1135012667535679552) (lf 13758472331) (lf 13758472331)) (node (lf 1107989974287171734) (lf 8265042163909842763828) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810635) (lf 891813891691561016) (lf 1810635) (lf 1810635)) (node (lf 3227907) (lf 882787997316579350) (lf 3227907) (lf 3227907))) (node (node (lf 10256777031044682629126) (lf 7084324429206577840156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8523341855) (lf 1135039062526099552) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 1099008061853302892) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 972878680487821360) (lf 3375425) (lf 3375425))) (node (node (lf 10773132750418740527108) (lf 7896071241543333707806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 1098963530625744908) (lf 48933703852041) (lf 48933703852041)) (node (lf 13429788191944845590604) (lf 5534689831825006821388) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3309941) (lf 134148204068944) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1105927) (lf 783720904101576748) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 1080976072298299436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262711091220) (lf 137999715794980) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16577880279) (lf 7969741118750436147220) (lf 16577880279) (lf 16577880279))) (node (node (lf 1215997190170861578) (lf 1144024264971190339) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 516139) (lf 7527172407557188288576) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1130522266879852612) (lf 8389402717) (lf 8389402717)) (node (lf 3211535) (lf 747687705076613156) (lf 3211535) (lf 3211535))) (node (node (lf 5973155849) (lf 9297969746852769595420) (lf 5973155849) (lf 5973155849)) (node (lf 581699) (lf 137997836484616) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 7231799291609604079624) (lf 7315726437) (lf 7315726437)) (node (lf 3457353) (lf 1108015258624950320) (lf 3457353) (lf 3457353))) (node (node (lf 8412526040113556504708) (lf 9371954882630858309662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 85221681266702) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 828739302619283468) (lf 139104127590605) (lf 139104127590605)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 1144021519279570988) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 9297969756748374245422) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 972868789379727398) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 882786897804951572) (lf 1040507) (lf 1040507))) (node (node (lf 1171593) (lf 1135024766928781398) (lf 1171593) (lf 1171593)) (node (lf 2056371) (lf 9298167925027583557696) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 1062958374113345606) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 7969876235535350530084) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663780156267462668) (lf 9371864809538799108124) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026930679425286276) (lf 1130534357481406472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 828737103596027912) (lf 7449944167) (lf 7449944167)) (node (lf 3408215) (lf 8707755023276515573828) (lf 3408215) (lf 3408215))) (node (node (lf 101716168319113) (lf 918833291304992820) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 85222083657748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114734831) (lf 1107962482066784268) (lf 17114734831) (lf 17114734831)) (lf 900827138327379996)))) (node (node (node (node (lf 1204359) (lf 878307491057238046) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 1144026466813460556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122059348295822) (lf 738675561106538518) (lf 122059348295822) (lf 122059348295822)) (node (lf 9224480056519836713138) (lf 747675608838094862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 900825483422752832) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 9371954891426951331886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272279) (lf 118757658394672) (lf 15101272279) (lf 15101272279)) (node (lf 1148555360443678942) (lf 7305649325995941199894) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516339626117) (lf 9297870667660967264284) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 1080987069562224716) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 1071975468972752984) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 7305793449980110340134) (lf 3244337) (lf 3244337))) (node (node (lf 1843357) (lf 9297933719155262193694) (lf 1843357) (lf 1843357)) (node (lf 57729796874311) (lf 891797947766325260) (lf 57729796874311) (lf 57729796874311)) (node (lf 197919140266056) (lf 1107960283043332104) (lf 197919140266056) (lf 197919140266056)) (node (lf 3260777) (lf 1098987168514834502) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2483200005) (lf 95668787241006) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 7527082324569524437036) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 1130533258909286422) (lf 16309182611) (lf 16309182611)) (node (lf 1684415537856004182) (lf 9076861011850404134926) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 11611119757) (lf 1144021520621748288) (lf 11611119757) (lf 11611119757)) (node (lf 171528109367348) (lf 1080976072835170356) (lf 171528109367348) (lf 171528109367348)) (node (lf 1827019) (lf 101165472481336) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 8707754997987748134934) (lf 3350935) (lf 3350935))) (node (node (lf 14429708439) (lf 1080958479038251036) (lf 14429708439) (lf 14429708439)) (node (lf 1564847) (lf 16844980251) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1130537662861443182) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 107759119401008) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 7527172388865490616350) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125765) (lf 698140415144149006) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091627) (lf 6125057699778824273932) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277175) (lf 1108004263508639832) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4764803079) (lf 900827139401121836) (lf 4764803079) (lf 4764803079)) (node (lf 167130062790700) (lf 9298122878036193493036) (lf 167130062790700) (lf 167130062790700)) (node (lf 65426915254295) (lf 90168208719908) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896665) (lf 882786895388868628) (lf 16577896665) (lf 16577896665))) (node (node (lf 1171591) (lf 1008918473160097859) (lf 1171591) (lf 1171591)) (node (lf 94905178124558540946620442) (lf 9298059838636526469184) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761885) (lf 1130533261996294212) (lf 761885) (lf 761885)) (node (lf 3227927) (lf 891802890870849572) (lf 3227927) (lf 3227927))) (node (node (lf 1261056277933621256) (lf 7896071240443822080028) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1630403) (lf 1130511267736879112) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 7305649318299359805448) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 882806689014251576) (lf 3457357) (lf 3457357))) (node (node (lf 10847144907794593103878) (lf 783720904437121068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772246155) (lf 85221681463310) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167084) (lf 7969876222341210996748) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 92369916755996))) (node (node (node (lf 13356032135) (lf 1008901980485607470) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 8265006131814288850990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 1062940781927301158) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 891794095449096212) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 131956428505155) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 9372081002112122585152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 1130537660177088582) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 891802893152731172) (lf 3178789) (lf 3178789))) (node (node (lf 8117414155484147122316) (lf 9371909845535072895004) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664485213765386246) (lf 1130538755527983112) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986864231) (lf 882780299124572168) (lf 7986864231) (lf 7986864231)) (node (lf 3391835) (lf 107759119499332) (lf 3391835) (lf 3391835))) (node (node (lf 101166412513416) (lf 900825489865244736) (lf 101166412513416) (lf 101166412513416)) (node (lf 130306960629957) (lf 882786895388696596) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 666610815545278478) (lf 16040943791) (lf 16040943791)) (lf 963856087936163868)))) (node (node (node (node (lf 1597579) (lf 963857187447791646) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 131956429095008) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978770662473870) (lf 882790749182656534) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980549875) (lf 7305793436785970806798) (lf 16980549875) (lf 16980549875))) (node (node (lf 42334217674757) (lf 963875884313002048) (lf 42334217674757) (lf 42334217674757)) (node (lf 16577405095) (lf 7379562419573154644020) (lf 16577405095) (lf 16577405095)) (node (lf 761939) (lf 129752774836272) (lf 761939) (lf 761939)) (node (lf 9408965512754617893054) (lf 9002749780780306956310) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 98966046916740) (lf 900812294920405020) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091053) (lf 1144046260438679628) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 130852286480488) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 891803991053746214) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 9297942726354516951070) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 972862741059141644) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 9076770936559321677832) (lf 15906726091) (lf 15906726091)) (node (lf 3244397) (lf 1098987168515031110) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074084997) (lf 112163273637964) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943849737030778894) (lf 7896071249239915102252) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5973254165) (lf 90170355744804) (lf 5973254165) (lf 5973254165)) (node (lf 16577880279) (lf 675621313334919188) (lf 16577880279) (lf 16577880279))) (node (node (lf 112711552835717) (lf 963880277192015907) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581241) (lf 9298122882434240004148) (lf 1581241) (lf 1581241)) (node (lf 2056403) (lf 1130534360702631992) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 972859989864153110) (lf 3178761) (lf 3178761))) (node (node (lf 3825393685) (lf 1080959578549895196) (lf 3825393685) (lf 3825393685)) (node (lf 17114325167) (lf 698139315229851656) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 666607514862911496) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 118753162035248) (lf 3293509) (lf 3293509))) (node (node (lf 125905424130181) (lf 9371846796239801221150) (lf 125905424130181) (lf 125905424130181)) (node (lf 118760746303684) (lf 1130493675953225742) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104127639725) (lf 738667310071709708) (lf 139104127639725) (lf 139104127639725)) (node (lf 3219847) (lf 9076870070726705397868) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 1008913530458210348) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 9371954890327439704108) (lf 12148170899) (lf 12148170899)) (node (lf 103366625961301253300994070) (lf 137999849750566) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16510779608) (lf 7305739396888977145876) (lf 16510779608) (lf 16510779608))) (node (node (lf 96217938911371) (lf 1144026463994478659) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548443) (lf 1080976073640476736) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 1062939679261065252) (lf 3375389) (lf 3375389))) (node (node (lf 1302683) (lf 9371810766343270563868) (lf 1302683) (lf 1302683)) (node (lf 5167980613) (lf 137997836746760) (lf 5167980613) (lf 5167980613)) (node (lf 6778560549) (lf 747672310303211528) (lf 6778560549) (lf 6778560549)) (node (lf 3293521) (lf 101162049732664) (lf 3293521) (lf 3293521))) (node (node (lf 11342766215) (lf 131952939434028) (lf 11342766215) (lf 11342766215)) (node (lf 59928551710789) (lf 1071941932995690510) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648386740300103782) (lf 8707754992490189996044) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 878297595318222876))) (node (node (node (lf 11342520455) (lf 864790088998453300) (lf 11342520455) (lf 11342520455)) (node (lf 99517816152213) (lf 8265042160611307880494) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1098969578946330662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 81370840432660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 1144037459110920259) (lf 12013723795) (lf 12013723795)) (node (lf 4362575901) (lf 1080981571735568456) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 16845176912) (lf 17114603743) (lf 17114603743)) (node (lf 3326245) (lf 90166933454884) (lf 3326245) (lf 3326245))) (node (node (lf 10551960982613777399830) (lf 1135039057962696732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430052551) (lf 1130484879725854732) (lf 14430052551) (lf 14430052551)) (node (lf 7986798631) (lf 9002893888271801679880) (lf 7986798631) (lf 7986798631)) (node (lf 3539291) (lf 972885278631592004) (lf 3539291) (lf 3539291))) (node (node (lf 11611234443) (lf 131954281611328) (lf 11611234443) (lf 11611234443)) (node (lf 990904631520952460) (lf 1130512368053829652) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017710) (lf 675618014800035854) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 131951864864796))))))
set_option maxRecDepth 524288 in
private def p29076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44b2898cd591dce05246ac8ef31dce050c74c80571dfe0e7c2b98e47219e42ac03e912f8d8e1cb43cd8596a25b154483f512b80ae3bfc1cf91298ae642ea1bcc7910f7a1d0c1bc5045858207e2366d0450d99449e01786c58f321e0436251259fca41fa83ac6c720ea164a80cd0750d8d17f62fe9018883b137c20e5123881e131a890c35700ea11d41c450e18462438288fc7bf0f3910761e684c68833106425b841ca23b033488dc7bd0d991e963da87a4a23308442ab83eb21e9445e8258252a1f7067c87d5115807a022a3d4c5e10e121cb43d45113830604ea887c22f03ae1c0c3da86d1019a023c88751118422443e0788dbea21b03740f347258f9e1c9416b50d3833e434a885c4fd0a35442628e90688e7f18e439f8708a20f193415650f980c643e2882c64d08f9440e1aa836ea20341a487fc0cd21321d1a87ec0ef1c1543ee0eb82552097412c38050f186aa011c87850f9a19a430486e50f7879a106a87ac59b0b6543ce143811c8bbf1a3c2ef50c1a1821d2a878c3fb06d943be1fc83f5098d43b628084c6a1d715e483450e980ae41a2873c63d0a95439628e90468f1f01f40a781450296009c8558ee71d32391c0b8828721011cfe39687b88a5b1efc3c7852c8d671acc39f50e38f7a1ec2870cf030822382a86fc59d0bb1415e2c090468e771b84376463b840a0bda31bd0570e75148e31d85230c6d43760cf857f03b1436e23781431d3143660cf858103b1435e3c28514a1ab0d1412a50d3845e075a868c14f1dcd433e0b88043205543361a7857d08a60dea865c1d7215f42bc3844fcd801a006c7e650c982e2431e0068017023543167f88744a1870a1c08f50c18f021c1a85fc5410bfd42f62ca90bba0d240ec3c850b98462075a81ec17321010dde1a7837688ff0d5c1dc903c88fb11f425a847ea16f03d407b8e4702ea046a85ac34d00d2022c0f68ee7027e391c0ba80f101de046c6df8e0b01ea00d485150b38ace40fa858c3551f9942b62b8860f0c72114422d84571de63bf41ab80770b1a0e241c583b7215a0eec77687991ab21e04029802f0d8b1b1403e50af8e5a1e6c2c850ad87160edc2ca85531dd942ae01680291b7d42a60c39076a14f1e0436250a580ce022a157c58900d60e22156c2ad05c60aba851c059011e002a817c19d205d4286035858508ce0e2214cc19f0531427e01f806b011542760cf81d9209a165a84dc70321331ed436850978a8e14ec2378388a12b003409d42998aea017c0ec429585320b6c14a50938a020dfc23b4ff78a0e17bc34b433f867e3fda848d08f15520c2c51a508f86020bec17e8a3aa11b423435386a51451423651086a31445422e25884ab06761a6a844c6472029421e2b885510c1e163c3c887bd0f6218d2842c1a5008a071a841c3cd082d420607c81188e1f1eac387507f8ae6165283ec56b039d41ee2ce85fea0f30cdc153507781f204ea298c52f0a6217fa83ac72d0f3541ce3de874320d106c60ce8033042606c2838c0f9023d41be2ce85da8f5b1efc3d6504780ae411a836c0190a9541ae2c09069869e0de2833c25d05ed4196025811aa0c7069c2c3854aa0c31cd435f505f8202119421c505d85be131a82dc4fd082d41660f6858700d2079a37cc07d0df2415e3df86c0a0ab1e54829c7b50e2d41462c9904f83ae413639a87908ebf1e043af504b8f7a1c52824d03b0eb1411e1a7837900fa1d0c822c7bd0d7d410e1d8839716b541063e387678f761d9a81fc355077a40f6020836e8c2b152c33a8615098d0d8e1a6836286eb0d3c1ba503b8f7a1d0a81cc4b3098a0ffa81bc19d036140c633a9030a06b0d342a983a306c540ce36586faa063184c263502f84de155401b81b2a05b154c1d38594a05703e408d469d8a160d0434e50298ce6140c329869a88c31184813c6b90ddd40965768b310d462cba344c4e50d11408e1e986770a0e17d434e82e50b4d408633886870d1218442b0854a823b04740078122a03f069401f8569050a07bc0e6501d80960daa356c00b0d5a1aaa80dc6730c7a1a6c25a86168db71eec36d5019867e1a7a80bc5550361405619d8698a02715bc2cb50118c7214842ca500f84ca0bda806c25d0551402e025811e8d3f19cc34f500986aa0694026802497c3158c1fb83688f5f1e443d1c7bd0f451ace35987ae97bf2f845ef84c6a00f3fb43c950058ad601341b650038f021cfa7f6c7bf0df11bfe07c8049051a047a35bc6b70dfd02560b180948dd73fb4375500189be3ffe1e683fe9ff33fe43754ffd8aca17627fdc6730d393fe63e787829fef19cc28385fd0d393fd639e86cb8f6a1b2a3cfc7b50f3d3fce33886889fe31efc39d476d8f9e1db27f7c6e10f091c363e2870c9fdb1f3c3e046b98d721dc27f5c73f0f021bf27f4c71f0f761b8a34cc6730d31002600480010aa60d8c7f3c5951fcb1cec3df87929fc707f41244fe18d761f227efc1a903560bda7eec1fd04493f6e39886e18f8a1b827ecc1b5062e087a38ec7c50e393f5e1ac835b098d3f5621884609fa309747e84fd386020bfc4b34fd183fa0c5c17b4fcf82b213740b54fcd8ace0dba7e5c6f70e6b1ef438046bd8d7a1cd2389c7ab0e251c463e787108f871f143e14fc98e5e3f1e3e786ea8de71e2c37947cd8f9e1f3235dc6bb0dcd3f160ad84f3064e05fa7e1c3d30829) (ReplayFast.packedGroup 6 0x69483e477d834e41620d8c55903611cae1ad905e8e3719cc7fb46ab80c641aa344c6710d111a761aa901c8d370d545f0410382c2040a30bc6750c2d08260d482088d2f19cc34b468b8ce61a6a0f3c1a703cd05de0ae8176839f06940e741cd834a07320e4c1a50391072e0d281ca86d70d541b5437186aa0dc22d3c6770b4d1a1e33886868d0b19c434246838ce21a0a1c4c357071110e61ad8438838f06940e3418982be06222fec6710d150db61aa836c86d30d541b4452b8a0e17f2291c58922410a2e19d9028845319cc34e41d986aa40120bac05d00c63802054c2eb05ca0aa2001c6cd00063bcc054805d21f9049e145903c80071b3400181d9053a3b9c0ba83bb1dfa0534723806706fe0ee477690a906ae03e40d3803d004a0f546258c4f087a049a0bac6cd00060a74773858d034e0d5c0338c4b189e0e24237847108e63bf40a68e47007a03e401283d5098e05d481541d99d9644b40ec8e0a81a7034c01241d980b6076477f8575033e3b6411790ca83b31b3477f85510aa63c143558eec824f40ac7828175215503262ba819f21720762001c6cd1dfe3a64093806901923b9c09f81471c8e3bf401e913d0a4603c40778dbf1c163b64047805901520d5c2c686e707123c1c228857100063bb41a68035045214ac2c8471784ce059408e452381923b9c74c81471dfa1b341c583bb0a4601847794229824e1634366806906ae0e242318501034e3a646258c4f01ea42dc01283d5098d088e11182dd04511b5e257841a8d57159c23f412f8d4a2b2a064c6cd024e01a40d38e991dfe0a7c0f68f070ae2032477e86d701520d5c2c683bb03ce44540458389045603747238027008200ec2288e0b01ee3bb46df808f069a033436786d50f7e1cb435587b9025e428a36bc6cd024e07b403481a71d32018402c8ef31c16163488640c98d9a3a64064805921f90326366812703da01a474c80a90282391c88a838b07720322093ce991d963b6489681271c151b4625482d70e561df2093ceff0d9a017c2ba819f221d032677f8eed0aa60d3436687170a463bf474c829f1e0e115c2b880f11b7e03bc01a8e0b011e0324093858f0a571e4c3c887bf0f7a1aac3d8800b025f14ac31c40c98a463bf474c86cd015201ac38b81ed0282391c0788dbf007a03bc705808f034e16340f3822b053e3c1c22b80c90da21ed436b843d025e3c1407a90c28e2f148c77e8e99028e3b9a380c5f30c11148e74c85230d9a02a43738f07227a3bfc380857121720a62380c6cd1dfe02a43738f070ae20eec0358ecb034e07b42c681e7011608ac01d80dd1b7e382c04780cd0daa1cb43cd913e8a473bfc36680a90dce3c1c2b8913d1d323b9c8688ecb0d9a0eec03583570b1a0e2422886e71e0e3bfc2b8913d0b2a40443c8872d0f7a1ad43d890ad0c72148c782852b0d9a42cc77683bb00d60d5c2c6838908c6119c3738f07189e312c3478f03027e102472384c7007a42d2373c3bb06ae11b415745b58b3a1752054ceff1de616d477e839b0ae61b9c0548eff1de6067c2b991268dcf1ef43c885968b6b3b643668eff1de644f4054819f0ae616443c887bd0e02075c11790fc86df158c878425b866e3f42054ceff1de615cc3668ecb00d244ec1c5839b07223bf477680412166022c0f68ee71db2000c723813f1d320016152866080071b340208355227a3bfc6268c49020a0dbc1b5856307b23c042c887930f2a1efc3da80f101de1e74364871b0e2e36fc7059111011e0844119822d0152095c05385b50b66137417f82b5000a000c294816b04b61b9c16b872b8f161caa89cc1a720b209041219138a287065c08e514184ce047a89fceff0b1e44f63668eff0aa2154c78290b31dd944ee77f8ef306f315cc1a783790b2d1c263968708a2231b348888252a2730a6c17b504f833e404c118904ea26f0f34201512d81de1b32828c19f04624142895c041077a4292893c70103b143863178660a1a3437485cd04d0b290a0625e848082e7049c0654123850205cc09147658f8a1d927edcfdb068d42ae81884c7020210e2808c571202140b60b98281023935660cf81d88d9b1b3476c47438ae641a2366cd591dfe1b341d9902d08a21d0c77990ab227242e476581451d3211d47838575033e0764384872d20231e6c3dc90108f1f147c2c947439dfe0ecc1a7857300ae0dec3a587430f021ef43cc86bf225a1e3c782502d9dfe356436683b321a242ac89c81451d320a74765857521c21c24396879b0296391c07c902d0b2a3bb42a88f05050e402a870ceff0aea067c0eb913521c1436e0708024a1a335643668483078e42ac85c81f31dfe0ecc2448a06a173051489b50ab9ab24344366cd591dfe3bf489583570d9a196c32e91391e0e3c142b885510c1e16443c887bd0e021ec489d90ab21720e242288638a1730e2c1db91271dd942ae2c685851d963c0c4f0c19f21711b368958efd1ab23b9c86d8ee722560d5c8228d590286052474c8e4700ea41dc0bc83390306382c02889e107120e2c8678dbf2156023c03e86cd019527867058ee70ada16242c6858505523b2c127825d045e278415a90faa2773bfc03b80711d9644d4705477189521dc43dd8778a27301540298ecb226f0a7474c51358aea434a899c553226315bc2c9512b9dfa356477f8ef3073e44c432e8f052256)) (q (ReplayFast.packedGroup 6 0x3a5e76981471dba3b6c2b980f120d236e43a2903b1fe21e443578ed521663b8c74ac5510b293a4e7498ef68d5f00d43574e93810603c46de8eed084e3a463ae87950b2d391e03487bb1d2e017482c4e1386960b6c153422d82ea00141168dfd1c02383c02f87aa84671cd42cc422d82ea0014119822d140e3a4a116c23302ea00140018e9300b207c404180f11c2608b41bb874720761d743c88c531d9e36dc2b9901d1d8e109c2c983d920bd08b622d8455045a314c32d8ed09c273bdc7648ed71b7a15d43de4a078f1e2616503812d130908ce03583890ada3c1c0ba80050466182457f812d13761e3e28486d586720622119ce9b1d223a7402d823703ae1c0c39a87a50f221e3c2f04175800605d41198e0100d21eec7814233800a05d46fe86d50006383c77f85752166384c2a890af053105d60ba80690f761b5400182330082391a6dfc2d90561002e00580cc885310a40664c578be610620e9c1d301a105d60ba80031b7e3a5400180051d8a01640788c570f7a3c0274ac5750b023bda6dfcec9072e3b3a62bcdc3072e36f20bac003000a1b540358f07071215b462b80590a5e03c481f817498af3a5474d8e911d3a42cc02d82371d3e154485781d682eb3bf40ba8efb0f7b023c3b0c22f18911b5600186d500d236fa36ac00318ae1ef2214c4290daa1d8262bc06b071215b40788c56a0bf15341b6505986f23a6a749ce9100b63a5c3e78e92a0a3069c012504f834e00941318102a07b14741b1400ba132002a74ace9b07463a5280ec0350ae61abc862837aa02f1d7439e45998f22165e2cc851d0b2d40462b191369e0b142c0c443d187a20252623cc45188e131a762ce9b072e3a5a74cc3e506c5312e8848362800b3b140338005001e04ec6258003008200ec78284190a12420c74c858703ce17cc5054e999d3228146298ee49897000c002800f008200ec7628f0500ce0e243dd8f070ada04ec0bc850908360f346258da91c0e40161f28a049897312c5028e0b1dc93c160338eff02ea08cc04783890f7615b477e805b027605e40658efb213208bc38181d69dcb36dc1f28ec69d8b020c0024e45a09a3f42119c2331dee0e8c77541759b860e8c6dd4005800a019c001808b01e23c14722817503da3ba47088ee482eb3a6476281751c22383a0bac1750f9e38447674ec598a63b12770c3d9084d312e7018ec51dc236e402d8c4a9e0b019c04580f1000a000c8028f051e063c0474c839702ea3b3c3f58dc2a00b019c0458e458f76385616081f098af315c7228e1500b608bc0eb8703213203340478dc3075a370276cced90d553fde02d91349fcf10ac3af87989fa3154c2c94f078b0a0e22782c1ed1dd20e5c7724f039c1e0e5c7044f019dae0e5c76e4eff9c1e0e8c7034efd9d9e0e8c7634efb9dba0e8c76a4ee78ae641a476cd0490855391670683ad1c1d385676683ad1d9d382e02d822f03ae426c0684c579db60eb476e4c538d5622fe860879c8fd708bc047858118911abe1f2903488b319a4308866684670e5c1c68ef0800b019c002808a845b05d47068edb0f9e3b320b3c05d0f9d001615980671db207c40d38e0b1c2a019c00180051db203c415981f10f6e39141528e11069e049476e8e0f18a6315c7868dc31c9201742be808f006241a43a3874d21320334065822d046605e409d80f50d6a068c45f845902fe1bb435782f902ce05dc3f54e118ae6165c3c8879520761d74834842700ba0f646d483e507ce381c7738e109c8b3bdc7228dbd00623bb4213875b0eba3fc43ca90351dd642cc77d8ef38aa21662776c3d907ca0f9c7758ef91dcf158c1b64e15800a0acc0338ed903e2069c7058ee7054a3854784814d1c9138562b985970f2240ec834837500ba38342298e149dcf3bd40a68e449db30acc03387bb03e13b2e25a84bd082d3a6676b8e091d9236f4117805b011e03340e9d0990e06074a705c0f92152105c1ac83d500490016705800305663a641cb838d1de242cc00281f09d33382c0338003056607c43dd8ef707463bac723c49d0a2e420c1b54e0b8566019c00181f11b7f1eec3de4c4f81560092626c3e5006a154c7f390349897023c11b8c49819a426c0eb47bd8f7a3bd41cb8f088f9f1aac2c0822f0e9a1c240eb47c58b0e079a3dbc4ab0f6d1efe27e90828f7b0eb41ca8ef68f7716341c447b7895e105a3dacfd721551eae2ba909c8f4f15d4828478b8a9e164a3c0c575209d1dfe02891348ef70154869473786ae4282396c19d202d05ae0ac816a82f7056c0bd418182b60602340c66d0d0106be0ce81ae836706740d9416d82b205b20b7c15902dd05a60ac816882ff056c0bf417d82b605f20e9c19f03a50dee1a7837a83af067c0eb41d5833e075234ac66f0d290df61a7837c8deb1cdc37a46e98e6e1ba236ec78b0db91ad639686b48dab1cb436a46c78e5a1b1a358c7810d611d2e3c0874a8da71e0436947578f561d5a3a7c7ab0e9d1c7e3dd871e8e4f1f1439346af8f8a1aba3a9c7c50ea51ca63e787288ef31e9c3db475d8f6a1d72364c7bf0d911aa63de86a889531dfc25447778ef212a23bac77b09511ca63ba84a88e4f1ddc25442d78e520b5a357c72705ad002e357800a8d531aa400546b18d62002a35ac6b500152f862a085d68f73017487547b180ea425a3cec06321b10abe1ab82ae8f37) (ReplayFast.packedGroup 6 0x27c13981eb1e1e3ef47248f8f1c1a15540ce80691a6a34cc01b902f0dee3fb43c985910a4a15bc2b98fbf1f461cdc783841106d6118c2378e3708123b0c02c84c701ee1aa41fc8bbc84e7149c03491151d1e3b3c139826f1f823c3c01f856903993b3e0348fbd01163836020803f1f1e392478745279f7a027c29390b31f1e099c03482b30aa63924787803f03d63832724c553007206cc7f687930b2e0e8c7d9452784ce01a4159809f1f823924787855d1f7a149c6258fa30f76118c233846f1f663b3c7c78039074606cc769d0070b2d3b3e14a803d1a6a34cc34e83cd098e139c08d80fb05223b2616c82aa98973c3c7de8c4b1d370e5c7d94c4b8ae641fc3c987911fda40ec6254527813e0e2c1dd83bd1f463e3c83f80390a4e1e4a724cfc100d20acc04f803f03d63ef42a88e0d9c1a3e8c0458e0f8ae6027c1c583bd20fe3ecc7c7879104aa40ec6f880eb1c6e01748344e0d83d600fc03483bb0b1a42940f38e0984ba0cdc1554e0784a6381682a85969c0712ac23d4e01807e022a6f9c7910e6a3fdc6f94dfd80d2022a6f9c0ef1c6d37067f68ec8813f3ecc04f848f1f71027e7de8fb9075a027a6dcc7990b2d36a60788df0989706cc000906886f70dec2c94bbf80b608bc2ba90fa977b023c6f84425846210947d14bb983ce073412d81ca8f7315ac0e6470b8ad6072a293cfed036510962088fbe880f00e48a081b2880315d42934379880212bc20343778b1a03740f343758b9a181212ac553224a1aba122c0f901a641da0bac2450f8904a619c82aa824f187c2a5400582ea109409481271bfa0014706825508322efc5dd9139028237cc01e812284ab05d40938dfd000a38340a38e04800b05d400283bd1c0e383c001838b06ed049e0ba842504aa04a4001800506ea01a41df8041083238341528bbf1776161c0f3824304820a8c14e82f71c0a053433281271be50dd61c583bd1c1e0ddc703425582ea04a47048bb9177a10940e880050716000c0f68e0f1c0a380c2cb87930f221e547f8903b20a61d741bc8e0d077a381c35784190bba15cc1ba842b084e13bc26683e307b610c439487750e161c4c1a2825504ae07ec10d82c9047d0de624182a50ccd04a60ba80050716000c1dd8e0d0252383a1bbc0f10d9e36a20bac003000a0e2c0ba8377077a0de4778805d0f7203c46e14a0786620d2a3dcc03507ca1ee216bc70f05ad1ee6213875b0eb23fc481d8c4a86f301741bc44558a3e38021bbc17500ba109403480050716281c7848edd011203c46e1808f0f723c2c2c381e70456033484c874706ee433422a8f0d054a3a6a3dcc05d0f7208d487f4a0782ea001402e838b06f11c2612e828e8bc3162c0f34175800a0e2c001817509060eec503870901e21b3c6de44298eba109a0bac0050716000c0ba8ef702523bd20bac0050716000c0ba8a070e1237042cb4175884a05d4034858d03ce08ac00283b906ae069c1c58003010a03c46dc8ef11b86023c01a83e50bc210241208095004a144c21480591d3603e421f8e488bc33c2c213875b0eb23fc43d183630a3e14742f04db9800a0e2c0018ecf0be6165c6dc8fe69d9f000c002838b0b2e1e543ae842b0c1236e2102c2050a953b3625a84bd083503467f28596819f034400380ce9d931e4c2c74ec7819641a238ad03b0e293a4625d84c5082d380611a85e08b4b14e42ea42098a120622048c5a501220822384cef707763c22367c6af07ca3a72212c4251c02000c00287091c1216041c58e911c1a0ef470786cf1c0d3a462128e01000600143848e090716144c76c470987160ee47078e070aea1b3e7e887931fe23a42212c00507161b3c02e84250e123b341de8ecf1d8e3b162b9855321791c2600286cf000610941c58ecf00ba15cc83487470eba144c2154425800a0e2c36786ab0e9a1c242c0805d21a600141c586cf0d563b7481d87910b02109476d83bd1fa23b52212c0050d9e000c76e837309060efc020838b0d5640ec3c885810f163b7c2b18513084a36de1ec83708d9f00141c580030d9e3b241dc8ecf01e23b1c7728db7084e405c3574dbb8aae023c01a8211014e3fd41b14db989162862367c003000a1b3c1c58ec48d9f0e2c1dc80f10d9d1d862ba87608d9f016c6dc86cf0aea3fdc3b08735011e1e447e88dba8d9f08bc02d8ef11b86023c01a83e5019a1b3c7f883630a3a1d826dccedd1daa36e42ba8c4d1db93b46286819a9d8b3b5c1198ef69d3f0f8c81a4e9da02e109a503ce9d0776281a74ecef507723bba212c6ab2092109274bc4df0a353a4e1e683fc9d231abc0788da89c8f13843414e458f6e442a708c7290dbd37063c98ff10d5e03c46e04a07877a3baa38ac7911fa1149e7228ff6846708cc7fb442d82e204721bdc791045b40ec355417581120012094c513013f3a442154005800600140ba822d013e37f403487bb1c12018470785730b2e1e4c3c887951fe240ec3ae837b08aa38340788da90d5e381c020849d06d614341ec842c813f08b40ba80051c8e027c50340cba092109a04fc003000a05d41168e4700b201a43dd81ed1d263a5c04180f11d3a3a7c02c8e111b86027c1bb87470eba10ac286849c813f0164047834f025204b406586cf2236426438a87590e8e0d14213906904ae149c04f86ac9d3b3a7474fce111dd13a760a38e111e11))) (q (q (ReplayFast.packedGroup 6 0x1240e346d183b6091a22ac55f177905d621886d0814b1be45de409f814a115404f8da71b6e015c0ba4db7814a11540ba8fbd0ae6027c6d3839f1b6d37c635f8735141134d61cf85731dc5312e01686f920b128262ba80551ab11c5e2ba85550b25149e4fb81991411101e27f868a82eb10447d1412380de05d2052c407013e369c71b8051014a3e3c017807d214e1e640918fd11f79048e0918f2b0aea3ef2203c0a518963e3a052c1231e56027c6d38e3700a23ef40528f0f005a101c2ba80510d7e032e39a8d58814b048c7958527009602947dc856b20aa3b7488183d91f460e2c7d980cb0d5502967de809f1b4e0ecc38b80a51be2149c025809f1b4e38dc028807d028a053c0168ec31ece3bdc787471782463cac04f8da71c6e1afc39a8fbd0efe3d3a052cfbd0a4e012c69a90b11f82154404f8da71c6e023c014805122060dac2b583d91e1e02943608406814b027c6d380290d923fb40528717036534d61c581231e56027c6d38e371f7a15d477e86bf0e6a1dec7a74d33808a072a293ce8f1f7a149c7a746a98ad63c0a293c1231e56027c6d3802b1c6e01447fb8707214e101e772807c8247048c7de4273808a03ca121c5070d1509062b5804d1771048e04f8da702463a3c120829d1d31090604f8da704e6048e77d8ec7013e369c7a78e3708aa161c0288d351a66048c03980f903ce090c12082a305ee149c787802d0aaa41d403e86c11fda101c0d98f8f04ce402a293c0490512071c18e908082473bec763809f1b4e38dc0288ec302461aa42938027005a00bc78787b91f1d149e04f8da71c6e01447a78efb1d86048c354807d0d823fb47df8f0f20b2149a7dfcefb013e369c71b80511d8e3b0c09186a908aa161c02481c7023a047c18e801703ce05c47ee46a99f821544133907d0d823fb47df81b30d513efe04f8fbf1b4d41f604f8da700fa3efe01686a98d523c3a091cec3013e369c09182871f7d048e71b8f4f1d8e3bb478790750246047a83ac09f1b4e010c0258df11f1e41641d586fd214e3bf2776c0490ad20a340e641239d8e11542c38d351a66003c00b80fb03ce090c12082ab02460bda763cefb013e369c71b80511d8e3e3c017905e9d8f3b1c7d1809f1b4e38dc0288eeca0d7011c1b54eed9df6027c6d38eed20bf36e403e4eed9df6027c6d38027005a3c3c2b58eed1dbb0edc8814ec79c6e3b747638f8e9dbb15cc04f8da7073e3b72776cfb91b723bb2763c09f1b4e01447f38f0f0ae60e7c82a83d91d8e3eca776c09f1b4e01f4016814f1dda3c3a82cc555177941562b5804d06e136e68538db8a093082c2a681caa03b414c1294fe78ae60e7c0168fe58aaa3bfa7dfc1431ecd3c3619d868a9e1715542b78dc117793bf6014805100f911567858f0d1d863bf422a8df11f7e3ef42b7809f1b4e3f94027805500ae3cac7d18fb3189a3e3c7fa8fe71f713fd623783b70f753f9e04f8da7029e0a747b34fe59dfa027c6d384551be200a403e4f0d9dfa027c6d384551be200a4029807d1e173bf47df8fbd0ade44ba781c04d22053c06014856f1dff41d403e4efd9f7a3bee04f8ee51b4d119e2338463098d11567de809f1b4e1154772c3b11f651e8e1ec836288ab3b9404f8da701da38dc028807d01da38dc7df8fbd0ade1afc85387a30f323d3c22a85929ddb07a47b34ee59f663ef4013809f1b4e00b4787802f1f1e00ac7478eed1f8215447728fa31f7e15bc2c987950eba109c1ec81d9076e3ee40a2814f1d863d9c77bc17101f23bd614181189ddb15ac14683710176073a772cfbf1f7a15bc04f8da700ae36de83490470e8e009c016802f0eba3c3c7c7856b1f6636dc2134ee3805a411a76fc04b21613b7601790468eeb1d5c3ba4edb8aba2ef276cc40b224527862bd89e09dab0a0c0e64ecfa0a6435274dc55f06c53a660a48f669c931d04363807c9c1f157c74c4e0d879e169a6f9c25d0555312e04f8c4b1b4d36a603e906103ad312e1d28fb284e709cc761474b8e9641a2354c09f1b4e050c09e8f6705063a3a212c58d03cd09ce09e8e8e813f03c404f82731ece07b47958f4f084a3b0c02f8fbd0aea07bc7878df10066083439686f70e6a434c71b81d704623efc7f687930d5210447d18fb30fd70e5c2c9409f9f6637c404f87eb1896022c1c583bb077a3e8c7c782551f79312e6f88f4f008200fc7c78f0f0446083462547eb9e9e013c035806900ca3e8c79587eb1c6d10966f8809f084a44ac7c78da907163ecc3678fbc9b5337c404f842522563e3c7a790a5007e3c3c111820d1f66312e1f2837913b510961398f671e9e07bc0f68f0f1f7a3cac2aa820d0aea2ef437b86fb1fda1cd482987931fee38dc7d9859304a60e5c21247bd80b61ef2139c2731f792ef6019820d206d149e2168df084e73d3c1398f2b0aea149c7d186a90b221e4439a8ff71c6e10447df873784620752354c09f0aa615447c790b31f81149e74d809f0a4e3e3c8598fc10aa209cc79585751e9e37cc2ca452784e63cac03185750aa60e4485e4273813e3ef413983bb077a3e8c7c785531c1d14963b3877684e709cc0f58f0f0a4a027c1388fc121663e3c7de8fb30746165c3c98ff10d5e36a2292cfbd04e607ac78785550a4e01a404f8d351a6639247c785251d1e312c8058fa3023a1a7407e87bb09ce0f3423384c68a4b) (ReplayFast.packedGroup 6 0x1b1e024803f02c60584804802703761b1c108874b16aa2fe43d48c630fbf08c42bd805504a6412c0eb47a982c6058480481e9029232aa3a5c21102ba0fac2ab9119126228dc3d0900306c6044c59f83ab18151b1e2cd803f0af32ce42bc912f170d15e6118857b00aa1ea40eb454585be0bc411284c502c212cc0b185450e9606940d6900910b61b1c012840510ae15e4108913f227a2e8a2bcc3570966131420282f102ba0b9c5d38d2b19aa33bc2bc824918ee08c443a80a10fbd15e62bc803503d62da468d83932033015c42cc07d20323f4242bc2df05e208943a5816302c212cc2629009080a21648a382df05e2089425984c502c605843a59009080a21640d280250d8e06b42a282e7227e092482891408e97151416f82f1044a058417381630e96454c89d885910ae09240d3802506aa452c1aa9147974e452466a4857a27621640b0816310a245048288d2b18b208c40198c77034e009442b8d1aa0a3214442c84c502c212ec0b183e71a0a1054118835720a231aa8a0c85102c2058c5d38bab04622e1c0d3802506aa452a89dd14122762e9a8a0c20d042231623e7c7cf046a08bc63d47cf898a12ec25984c1178208c45ef474b85be0bc411284c50966327c3a58b8a8a8b0b7c1788225098a12cc2a28c9f17161b1c3a5c403187e084c42c83e719251b1e5c58c9f05be0bc411284c502c212cc0b181a52012216c012840519160d5c1f58557006a323c3a588bd06c602243a08b4d0d8e451a3a5c3911935151616f82f1044a13140b082e70966058c8a0874b0a8a091c8a881a520120094202835722ae2e1c5bc8b93172e016c3e783911745455e108915b10a1454617382df05e208948a08545048e1d2c26281610966058c8ab821122a221440128355080a456e42c83eb22b3318c1178bc6a2af2e1c5bc8b85045e083c42851518e96084416f82f1044a1d2c2a29141106614dc26284bb0966100c20b885922a2452a895c4bb20e70d5c20b485b82c2058c42d45458e960b7c1788225228213142598403082205840b18545042221648a583e706aa40246358ce5004a000c2c080630a6e06c41b686f7071641ca2a2c16102c6455c5c2820f10b2452c1aa80250a9214dc29f854510660db4044912aa2af10445cb8b9b02c2058c0d29009004a2e4c8a5838d107e22f48aac08907854186830807c90b7072c0d28535004921660b0816310b2216c012514ba2960f9c1f18b92a2972e6c1f58cc88e970b7c1788225228205840b18ba718ee1d2c01281a50a6e31641068833229633548a88cef0b022e9c0d28c59041a20cc019853722a60db41c5904701122da28a9c4c50966100a8a8c4c509664544201836ca2a30ee40f9514b85be0bc411281a518b22e9c10684c509660d74202914910b11d2e16f82f1044a450468d8c7706ae33bc031858106aa33541c885530e9616043cc87eb1a01450626281610966058c0d3802506aa0d5c29a840522822e9c66a8cef006a452c62c81cb03d62da468d914f875645362b99046a2970d5466a820d10b645261f28d0090af0d5c677835519aa0e443968857106a1bf404490a716d2451e02b807ca28312cc2628355080a44fc25984c506aa1014107885b22822e4c1f18b9aa2830d548a051459fda1e4c2c8513f8a6a0d5489f821110b645061f583e7199144fe0b0815d170a072c0f481eb171e2ce40a4811b16f944f65d58ba70a9e0b7c1788225171605841738163170e09241188851041e2e140d29009004a2e4c1ab8b9700c60e443d3485182c2058c428884f004944ee1078b84a25f058c0b09009172600fc0248b3916fa110c5d7856902922e3c0f4912ea26b04b40be42418b1a01dc120512f850a0722896c0a102d944ae0f981a5004a06fc2a545b98b7217142a55127864213a48758ff30c3e18aa62bc37f01d2315a2d1c6770b46131a892c4d11d8d448e278866f02b213443935121851a4352888c2030499443e1aa835907f918ae2e185b70a95188e311862b0a95443627784f115d544261c183be883f02f40bb42818a020a0420f50ff89e213cc4da50fd9eee36441c98f92a1f7076c12550f181ae0e1c20c504189aa186c340904121bd43ae1908686a1bf10c42448448a12f13a484b421985fa094410c50d98a8218b286ac569039d093e25383db088d092e12782e50495434606e85f304994336322871a8a57191429550cb80e20e2210cc1fb043143162e483fca187076c15650c18c3609e285fc435020542f61c39082a16f0c547f950b58a461eec15450b387aa025271bc3091c6e186c37487cb213542b629d90bea157025c10d50a98aca0722851c6470d1542860e881f0a13b15a42b285fca13716b426c8680a12f0c847f950758e1a1c7483a45f18be2422283fc5f301ba106a83ec105088d41d610c82d304f13f0631386869f7f158486f4fbd87aa035404a4fb98b8e16ec2a54f0f863e3c3a056c0b301593ece0da828e815b02b40124fa38c9a11ea7c7c25d05253d9e394876707b611127a7c5632205077e0ef82a69e570c7c27086869e1f13847724f038dd21daa77dc1b505213bde1c2854a9b4f14cc6d34ee58b963fca771c1ef1c012676196832f13393b1e086816a95030d7c5404ec38b5a25fa74cc76708893a3e136821a9c6f0c0c26980a1022605ba6dbc6e10db1369e2a085d4838f)) (q (ReplayFast.packedGroup 6 0x1d2e0048c1d0e96216c609c16102ba046a526c3ad19251d2e3a5800894930ecc1d38b4d0082322a3a5cc1d0e9600f442dc14117dd1d2e60e814516991516020803d191610fc5f7400999361514004874b169a0ec4649474b8082322c1d18c92810f05840af846f0275002664d85451412009c5c584c502ba12cc0048041007e00f46458c3f17de324c1ff86af07ca1d0435b81b3021a248404389608013326c2a28a09004e325c5c58b4d001201f43a5885b190d28262a985551916013461f485b90b6196c653485ba14e1e6442bc5710b291e760e0821e8e971b047f68ff10e96322c3578c928e9701340258c3f205e2fba004c05700aa014c6478c5d183a3fd41528c8b1926329c1f285710011151664b8c9b02c2058c2a28025034a069c29b8c3f18ba15542ba874b0f3a164c3c88735207e28245a6479d8a6e0e2c881474b99262e2c6458739874631322a2cc9319362e2c1aa8c8b0d5e1cf43ae83e50746109a202c14f169907260d38c5d03631cd43ce409b8a8a026c64f8b8b0392322c0268c3f042601045a6802703621bec37e86cb214e326c64983e70762029c003807c8393026c5c58c9f0a8a0b7c1788225098a12cc1ae855707d610143a58213187e00fc0248b4d17de07240a58c96839301245f7803f169a009c42b885b06c61ce439a8a4d039215a45244a4d80922fbc01f8b4d02c2057c09e8149183a321c09d81e908de31743ce8c8e90af00fc5a6885b037628140248bef007e2d340b0815d02be04f40a48c1d190e04ec15c849503351d2e25984c506ba101404d8b8b193e0fac2a282df05e208943a5803f00922d345f788570292321a42bca4d17de0a1442b8a36949b2fbc524c44319451d2e25984c506ba101404d8b8b193e0fac2a2802705be0bc4112874b169a30fc1f5855703621bf4801836310b70e94649474b807a2f7c5f746c781863a42289c4bb082d026e04d82df05e208942a2851319aa1b1c5b4803f007a303c89d84b3098a10145d38d0107ca2f7a363c09b0a8a144c66a8ba7004e346c1d586c7229e33bc2088d2b0ade313468046c7813615142898cd5174e346c1d58bdb1dfa1b047f886af1a01144e013804d0082012c89d8c5916d2303c0a58d13027a30d468d872d0dee1cd40b0815f029204ec65d846f053a33bc3ce8c768137151416f82f1044a216c04d8513010a12cc020803d098a101452482110d8e0fac5238bdf180a0e8460046c780820844666914b0922291a289c09b0a8a216c2898a488ab3023c053451396c2084416f82f1044a131425d84b308062d741f3851b0a26293204dc2df05e208942a2809b10b629241088027098a12cc363840316ba0f9c0798c130e962d542ac8a4708222d641cb8b648ab315641db8b6516b215cc3f590070361304e10883e70aae304c1c588629827291c208838d16b11b1e52484c50966010420280410422452c3634bdf82ba043c4984a49804e2ce4020803f172644ec5c28ba30e5a1bf48018e9f1735218e74e836290b7216c4318b9700f2264c04d486390b615140138ba300ae153c1cf85731dfd216e03c809b10c6216c1f38a2d99ca264e20880f290b7218c26284b3080601e404d854505be0bc411280f310b6084403c8a2d148e264c20883c2945b0ec42088cea9327012c0ae89310822043c5fe4863898a12cc20182110a8a0b7c178822510c6182c527486380ae0f9c8a58cfd009a3f9c001485b8822339242bc15d021a24c23efce4906c51ea61f58dba8f431e84801836281370bc4173809b0f3f0374126474b8e9601340208b448e972d5401f8c428af3307c14e8caa820f012c5f480c5829204f4620829d182d026e2a282df05e208942bc913b018a1d2c04d8b45020e1f7c61e41078af21d2c04d885705be0bc41128545018a44ec08387a88b67414c1a28256820f009c5a281f918aa0a7460b8053020e01f41d5813d1886012c5f441078a9e166c360911f0b660f9c001409b8ab2215c3a582df05e208942a28579018a166c89d81b10df61e7c2d983e716ba215c16f82f1044a15142bc80c50b3644ec2ac81b10df61e7c2d983e70dfa452c0ce913b0a8a009c16f82f1044a05740258c010c0a24dc04d810707163c2c67e410790c6057449b8a49020e01ec35848578e960b7c17882250a8a15e4062913b004e2e1459c8559206e1bdc39a8857170e01544f04857970a156401390371fda1e4c5d1856f0b260eac1cf83b317262e5c5cf804b1fea2df409e8b808f5318144ef474b85be0bc411285450af2031489d874b170a1564020859b004e1ea481b474b896613142a28041080a0b7c17882250af203142cd913b0e9615640d887a98df61e7c8a585b28e97010462183eb0d8f020c4ed40c5a276316c2ac8bab004e131425981b10df61bf436590030d8e01040258b6d1826100c68283e7098a058425d84b30982057c5168993014e03145ef814b027a345c61c841508de444a363cbab004e13140ae84b3080a33641f5893106c61b1c5b6803d021e304a363c3a51a0915e62a282df05e20894262816102ba12cc0b19009009210142bc8cd91756304c1f582111262276c0dd810d146d15e625984c502c6058480484050a8a00fc16f82f1044a166c363857904221d2c1f58605149d1d2e1088b550e96318c0f3858d1986334402b839f0a9e3c023a5c23113ad) (ReplayFast.packedGroup 6 0x310c1d18c5493af020c4eb49e382c2058c1aa8041004921c642882e705e2091c45e8099098a0584259816307fe21d401280850106278a41bc8bd10a20264004816102c62e5c5c38b7906ae20dc0128041172628242008ba2906f026442882e705e2091c45e8b9700122e1c5bc822f0a6e20dc044887108fe28265c983a31745264e1068c428a2713141b9851292c3026426281610976058c0d2803f004a0d5c20b88c981de026243ac357013200245cb8cc307ca03bc1ab8c6705e20b9c1238bcb045e21d2428c09902c2058c45e8ce506ae21440d2803f004921466358b9b0132002417882df05ce087c001820d01de091c5e7822f13ae020c42848bd86e6026441ac4c5097620ce0778416820f05840b18833106a009204cc009020e232404c48b981ba03ca085c07d0d823fc48728362814b33645e3812318c50266262816102ba12cc0b18ba316ca33f4675802907320d3c02b8993014a083462a81a520120ffc1e18961117222f404c80250092302c08586c100f9042e08586ac814b2e8c5b28cfd19d6264c1cc84c502c205742598163014a31540d2900907fe0f0c4b08a47117a009402481c11816043455640a580ae0e6401480a49327015c1cc802902c2058c1f28cd120123154052d0e501492326083899316ca28240b1816106ae069c012804b181604f46188ff511912826004810719fa2d945d1816302c20d5c4c981a7004a009c6688a2d18aa01246058a0917e704f46184a0982c605841ab81a7004a009c5d18cfd145a31540248c0b053a2822516c3a514592f1630f861686ef10941bb824c976f19341554bab980a053c5f94b8b827a309a526c14b18dd292630f8686945b11547f58e0e9327041c0048ba316ca33f46398a2d1326347a516c055005205840b1823113c21c0c3839053214e094c03e820d074a31548048cd09413052465b48c98296343a42dc29d1861029e81980a6907b00b40148b848e97023c88041078e96041c41e8b5d072e264c5ac483d820e1d2c1d8839f14591d2e083816102c61d2c80487d78fae0eac1d88cc88faf2d741d18b548e97041c004874b02c2058c1d983ab07620e7c6648cf9173634140018ce506aa083482c86fb20a6094c1188c6b034e3fd40128c27009604f4600474b96722db45a2856f051b15540e4d14520b1041e14681c9020e2e7c3a5885b170a1554016883d214e1e642c9856f13262eaa083c28d020e2f144c984c50966058c0b0810720120ffc1468a0903921f5c4648ccd07920f9457d48c9851a041c0b18161034a0d5c012804920122e2c5fc813d010e307a3ebc16302c2402467c8b8b1991041e004828d03921f5c60e8107149a2eda083c009051a1f5c60e8357141207240b0816318a2000c5248c5b0ade313462183b71192282c012810703e52926004828d0fae264c60e4a0980120a340e48a09005229245e2914d183b131425d84b30982311c6258f0b00aa01440298cf318ce2f2c6118123053a07e260bccc31a6a310a5e2c029098a0584259816320120ffc1e18bc517a745346614bc580522f14672857320312f160d2816102ba058c1f28c4d117a28144b08573004a06ec0248aad021a2ff2524c28d0012072450484c502c20574259816306ae292467c8bb718a206948048025199a0ffc1e4804907ca30140878960976f312c78580511a2e10445e94a4983920a345048a490c112e2e1ab8bb70f263fc45c586af027a021c6134bb7a2661b3c6824a499b7229225c5c16102c606948048025009230043578bf8949300a477e807d00a6021c5244a4d98963c2c0288053010e30e4524c411176d28265cf874b10b62e140168db9107b01f4029883c90b71d2c1ab816102c60694012804916fa04f441ec08717011d2e0b08163172e1d2c2b9805720122e4c01788588faf00a48a6474b970a34d45cb4595898a12ec20a428d96720a345aa86cf16b90a3659c800902c2058c14641c9801205840b181c90b2a2ce45aa828da0120a345a245958b2a2e4c2cb80290f32429c03e814f028a01546558c1f053a318a2cac00902c205740b190090b2a2e142aa802d0b2e1e4c7f681b304ce05140a58b8116fa012c8404595851a058c0b090091b7200a403e814f028a01546208c17053a30f2146ced320b107260048db9051a0724068802f087e10f42ca8b8f0d5e32ca2cac07d0b2a01540ae8c7f21e62faa2cac15d028a165414e811d050e30ea2cac29d17c915160b0815d0092046a146c1c916722d4414685710aea2dd414f8b48851b154c0b0815d0b2a10fc3c98b3f1fda10f422a8b71168a0a1c02481208393154c0b0815d0392165421f87931fda053c59c8b3f08aa10f45a28b7100920a3409041c9839210163c98596839315d42b9816102c63fb421f814f16722d645a48b3f08aa069c5a2804906ae0092064c59d20c5002600480c9190e101464d800901922e2c17882df149a15140d281a7043e30fc62e81f1006615542ba874b107a165441987930f2202847f881c906c6323c1dc8c8a8a8b00242a2848302c2058c012835506ae0efc1aa8c8b193600245268b8b098a12cc64983ff07ca22f23a5c15d0fad03260048c9b02c2057c3a5813b053a0a8462e885b1492282406480550a8a2d3242dc4c1090612ec23b835702c2058c5268025034a30fc2aa80c900aa016c5a680ef1789)))) (q (q (q (ReplayFast.packedGroup 6 0x1e643bf8fd1132508ce42c835706da01e404d815d02c60004013802f005a00ac43086c311920fec060820b043a30f428988710466264e208886a9193310c5fc85650e0e08740e7828303ed21661b6809b11920004013802f005a00ac42c857313260fec60b8bf9043a448466e90bb1d29264e0ae816301820874621856306e11b36060821d0d992326464914d19c9232646489930d8201f402b805101da2f2a4c9c09b098a057425d84b30982058c7f88fed13262f4c81a83d90182082c10e872d229a311a4c9c09b0ac625861fd837091930114021804711921b0403e805700aa014c5fe8c671846052414e8cae9193305c7f68553229a2ff462288bd822206ca43ac3d907f6324c81a8c8a90c305740b1886090e70fec6644859898a057425d84b30982058c6238859198521c60ae816319b2216462d486b82ba058c5e3885917752186013802f005a322c61f885987f60874060483d804e411a1b6c00910b201b4006883d00522e040a1836d171d20f6004804f107a2164037887110d6218482b8c7290e333ac5cb8ce500520ec482f486b8ae60e7c82348678aa60d8a430c39919f9216641e8e90907f31cc63d913318c520f603c800900e203ca383c0450e0d1d860258c128e0f159410e81ca8d8f03c400440cb807a046a04dcd010196026c0788ba681972da441e80ca8d8705840b181a700ee0092065c6c718b200b40658bdb00a201f4361875d02c6026c5d38707008e057417882df04423b8406047078d8e316466a84b3098a0ff40658bdb01362e9c0ae81630e0e2da41d280510df2082c0608043181e052421f84431976344c32e8d2e8e0f0bc416f815d02c600ec11080c08df3157c01c86f9206d1b1e04d8ba702c2058c0d280450ec231dc41f86c72012009466a835719de1c1c0758b69005e415a383c09b174e058c02284c502c21b1c0d2912b00491b1e04d8ba70e0e1b1c0768bda8e0f20fc3b08c7700e22f6c3838cd5193e100468d470780ea01c40358b69009e2f6c61a883f0ec231dc04d8ba7008a346c0a18cbb193e08bc3bf87030e0e414c853825300fa082c015879b0506303a41fc83f107a2da241fc83f00d633bc1cb8d1a907f026c5d38045034a05840b19009004a0d5c66a838d19dd1d8626284bb0ec201bc41f476181362e9c02281a5098a058425d8163004a0d5c20b80cb813603b45d3409b8ec22da40148d1b0762026c63b80551be201f204dc0cb17b6025c037809a90a3015403e476181962f6c04b87608197131404b80cb16d212ec061841700d6026a065c0c3098a025c25d80cb001220fe03b8416819731dc028883d1dfa1afc06585751a3520f61d88d1a8af708dc2bd8c48906f0ec42ba8fe48fbb13e40c0476180ca026a3a5c58907111d063eb88591991109603b84248d9f0e5c77346b785860d2a2a2c0d701e50dde004837701ae2cf2289c231222e27821bbcb39169a0024027808f06ee2d6403b8b490ec22d921bbc0c30a250db60b0815d005620f477a8b7c820f0b1c1a540a5868a226204cc5750f7900260528cfd01320db40d380a502c2058c1bb8009007e00940ae87d9021e15146004009814a00241b683770132069c4f18cc9098a12cc1ff82f105be087c41b810713b602141af89d886ef02641b681a713c602946648553173600240b0816303d6000c5de8fed0f26020c012835719ca04861c885731fa1029604c836d034e278c004816102c6048405281eb10a20ddc6688c5519d60f9401a820d0abe40dc1c68feb06c50dde26284bb096613041bb86cf0d5e31343a085730d6e416462346cf9986310c2b990590aaa3702052c09906da069c4f188610fba02941bbc3970746330a052c7dd10c20db41bb858703ce08ac09085dd0132069c4f181d10d9e330c052857300ba1d2a367c16302c20db40d386cf004a048426284b30132278c1ff83e5107d1b3e004886106da02640d389e302420bc416f803f043e1b3a3eec00910c20db404c81a713c60ddc2c381e702420bc40b082df02c60d5c012803f043e219c367c6cf007e1f7404289d890cf0e8c2f987dd13bd21861b684c5096602640d389e307fe0ddc091800902420bc40b082df02c633441f28e9106ae009401f803d043e3154605820d17bd04865d1836d06ee04840918099034e13140b084bb02c6218401f886690c3069c4f18b93074613140b084bb02c62184433d073004921860d389e3172600f45be8861088610fc5d7865d173d218601e8b7d170a0b7c1768b8f051e09bc04289ec824302641b681a713c62e4c0f681eb17462e3c5c280830072154c0b0815d02c600941ab8b970ae61fac3c98fed036640bc133812116f90dde04c836d06ee131425d8415034e05840b1885186ae020c0124595a0b2407437d437786da0bc417383770b29213e1ab8414906f2e6c10680028fbb264c5c947cf822241021b6c8c905be0bc44b0821f10a20264004809b106e1f743e7884f041a21c482c86fb0dfa414c801836d0d5e45621b6c5630082041c044836d13c621842f785c910d6219c351825690e32f5c1178c72909f30f41178bba8fbb002441b82e705e2091c45e82df12c2087c04c815d10e214dc42787dd041a0284622887308fe40e2438c851001220dc17382f1048e22f416f8961043e026426281610966058c4f183ff10e221d401289d7041a) (ReplayFast.packedGroup 6 0x2db619c82f696d306f40fc4b658e16072c01f83c896b3152c5aa81e505512d56320864b0a952d462f285eb0a9504a612e8128969b0dfc1df4b498a02106a5a2c37f08f9179e2f385ed0a952cf61c6912883a7016c0e94b3989fa20da2bdc05b0af512862ba878a849f12841274255872e09523f5c5730fd510061d18400949b0e447624859879a21623ebc4ef0fad215e2b7878a8abb154442b41638aba058a3e7c3070f9d291e27b9134945b0c147634a09862e3bea4f6c06d2225278e02d90d290eb0c2443a49e189fa43da4edc4fd1d2d1dfe18d877e8e2f0c3438b46438a0e190a4ecc4df226d275e01c8e9a9327019c83b49618616426a464c04b1db90cf6284833c8aab15942aa42758ace09d2361c3570d851c2e026870a917b13a487547bb80ee1eea3cdc04d0f3521d626d912c90e7136c7ed912c90e31354087830d02d521ae0ed907890c3190432585b890b713fc786433d867a03a40c44859a0220ffa41fcba1173e131a41ec1370f1d1186230817e906f106c257851a906b13dc096817e8faf12147ea46d1866e1b423d1c50b06821a2a3bfc6270d091cde2f782288e2f13740b646438bf2190c34b47158c8a1a5a366c04b1e9d174e2e986888d8f17d42a546c18c86439a2c0c3410a1608a434585e921cd15e61a08f048aab011410e81ce86ef0fcc1fb84c686db1584064427580960dc20b1c2750365021e24c8666808701d4043402da172075a013c36d005a2d742aa8b3d004e2d841bb809b16ca0eb40218b59078e01742b9836f20d21c545aa4043804e00b41b68b6116ba2d941d68b4d0aaa2cf41bb809b02ba058c1ab80430d862d2411784011fee2d5438183fb20a60304105825280872d841bb804700862d5421f8b3e8aab00b41b68554804f009c1b6c36d00d61b1a013c02d0af20e2c1b683b716aa2d941ab85810d860ddc0218b3f008a2d142218b71004e2db489987931fda40bc32e8b50804f00b41bb836d06ae15e42c086c301360e2c1db8b5516ca154c0138043167e01145a2844316e215842ce90630c222dd42b88fd10f263fb445e4581876e2d545b28b4d07162d242ba84011fa22cf43c8873508222d242ba8b4d0e6e2db22bcc02d16ca00b41bb809b06de1f5c0168b65005a026c1bb836f16aa2d341b683570af21b0c5a480ed08022cf22bcc553001a15e43c991330b262db42b88f0708da2dd21b6c835005a0db41bb45799fda154c0138043008a2cfc45e8b448aab03b41bb4405803641b21b6c4c50976042e0768416818b03b400440bf8baa02fc2eb402d80f2026c1b6802d07160dbc3eb802d06da026c1c5836f19a20e9467e402d805a0314639810b19d610142c0883c880b00b40628c7300aa0db42028cd100f2026c2aa8c550aca1c1c10e81cf03ee0a0c1428c0b0886348a085c02d018a31cc02a836d19361014668802f013605740b1810b001a01c42aa8bd700fa315436086bf043a3fc439a80c121a60f6481e410b86ae00b41b6816102c6042c62a81a5008a0092085c36d018a00b463980550af10316016836d02160d5c3618043181605240628cb700a6216a062c02d06da1014668810b06ae1b0c0228c550abe010c605802f00fa1b047f680c482171014668802f013605740b18ceb00ae1b3462a821d008a03041ec810a8d9b015c2bcc40519a215540218c0b029232dc221843f1a4619746874555880a33442af802f02ba058c03e86f90d82082c7f887a30181101604d82338ac6011c4b0402d86da01e404d815d02c608cc2028027005e00b443986cc880b08cc42c836d080a155441f83570d86011c664455586da216420283570aaa1b0c0238043008a15e22aac85904661dfc0b081630e2e40240018d05192631ac2aa87408eff013c03b807119261dfc6354405880a08cc42c8837107f31ac02a8c9308221dfe5e790610efd20de202835d04661c5a3a0c0550f4d1c5e03c8d050ade31ac02a8740880b0db442c83570d86010c1198c0110b20db411984050d823fb41ab86c3008a154c062440586ae1b0c02180450aa620fc03e8405082244cc682440580a22f3a119c85906da08cc38b80470086011441b8405082215e42a98597107f00343c987991fda429c03e8053018a2f9414e80871755031645e80c48af3310c5fc855519b215bc2c987931fda40bc09e8578880b011c022804306ae026c2028c4317f22f1c2aa805100fa1b048538fed0f3206cc2c982750ae215bc66e8ce1107e3362202c045008610142a98fed0b2e1e64853807d00a22eec45e8bb2907f1674308856120c520de1b68717008600341198859106e01f402a805317d630640438a4c906f0db438b80450086011c008823310b2429c3cc8861107e015441b483fa14e1e641ab809b18c620fc5f5859d0b0a110c7e88c7f0ae2158464186110a9521866218c3d0aa61cb62ba85928e2f08cc42c835706da026c0b081630d861cb41ec83fb0e2e218403e86c10d7e3fc439a8875206a310c63181a50efe0094038886a90c305840b1804f00aa00940d28c3c8e2f0db4119872d10b20d5c361887101360fec1ec86c1214e3fc43cc90350e2e318a396c85906ae1b0c119836d02ba058c060820b10c21cb437e90a710e301f402a805101da2f02430c09b02c60574060821d04160d5c3618c3f187a01542ba851300fa316c35f90a70e6a)) (q (ReplayFast.packedGroup 6 0xa42851c0550f55428607e811aa0a313a42fe406f80de414284dc4b909861052840c30d148527ae19789eaa0f30eac7ba4b6d82be2db263bc50118ed41b68368f7f07263e6a839c3911b0941b61cf83ab1ed541862b285daa0af1aa41bc4ff5863204545c78ff4a0a317846f94de5841e08346f2504b83b20da434e85670529410681986049ecb049423c4c3189563d92130c25f05de0984618503d86322e3c1498291034a04527b0c4e707f926464c88875122502d605a802497772eec7b050399f223e941cf8d8ea067158c1b4502385c60b6414b501d85fe0bf41808938a0373fe40bf5019871214ec21c5011877e158c2ed5003899e13345704f65895e1052797c49315053c567978f1504623d927fac177004a12b40814feb9aca359c0a48e5a9acb3cbc6b2814b1ca91176277845c9fd312b430b421586820852697c6430a0e34bc2de90229fcf0ca419389ce9a5f049c69782d90d153f9619588349f7f22f47df90969fab15842ec4db98612319a189ca1f032a2b0c0c88313067e25e44e58a9306560a2c1378b23062a20d439d8db886270b1c1894fcf8c321a1a189c26f06620b6c18a831303222cc44bc89cb15860cbc27c8db90dbe3f1c41a817f19ba2c8a7e4c5610cc12f4e0ae8bd29e1b07840fb4bd389d22f4a785c565039d2f7e1628bde9a9b186c0898d4c9e0b140c7fd4f0188220efa65bc1ab0042006409d82b084d317443128684842b057c3398fdf196d05be0ac8269042a05ba77fc64d02753bf618a8efb866236ea77bc049043d3bd613186dc9da712645a6463f8c7e3b4a773c63f086611da76ec63f0c923ee2769c6490b7118562c486149d8f044486f4d0f8d2a18bc687486b860e1a0236ec2c110d509e636e827894930c7c5244ec5863e0bda74ec5650ba908a61a0867302be3f7c7f985bf045133e61828cef1fd233e236bc4ab0dad36e61828db9165d3a6e30c86809c930dfc1e34e0f86be113a6f8c5cd0c15174e18f85d29b8306940d381f09b770afc1a54d0f85a609646874db9821a3f3a6dbc5c90d0534ce09681529a5f1b042e7c4e50b9d344e0f88d1303ed34ae27b8b269a470c5434345cf8b9e0b5e3128682824f139434486870b7a173c093426f8662041a135c2db05550856137826b05ae0852134c30304d1347e36882eb10d51bae19d86ea9a3717cc87d4d17994e1b8a134c6df0dca1c9438782689a2700fc86a4d0f8552074411c426985a609a410a4721835a428236ec6dd0e41341630c86609a03087c11ec56504790a8e151824699fb098c17b423d807e073211dc23d059e08ea67cc113218133ce26e8a2c99df0c1426b8ec68f7301343dc4ceb8f921aec5164c4189ba0c346208716842f0bf410b46238636004c3118ce5852601241484ca382e2328a5cdcb9b0d09338627c832f02fd1f7619787dc8b331cd41c5859893af0e2c4eb4cdd824a2eda66cc5f321ed33565b9867b16d507162b085da822f045c0e2829499a3229c35189009987080c85941a98352069c12440e781ce330a666c28f1936072a31dc25d0c5218845ac45fb8cee18ea2fbc5f70bf6152a2ebc5390bad332609a81310049330e125911103c6009265dc31b1f8132de27286890b7a08a220fc4e70632107a659c3cd0bde106a657c435098d2f3e18c8117179d32ae3778ca78db6054a1e9c41b08320f4c77b4c178672305a46ac8d511b20092651cc9b1a660a3a64fc33b2145326e14785690525325e0c387b499270f4c2ed41df8672077a5b6c25d16d9323e30c90e0989313dc2448c4897370a442b28b9a99171f4434a4beb97d61982643c49106be1114253c4a707d9320e0de8290988b04dc6224c7f80f2054263dc50921ed31de1c2841498831ba46204c73866a2e4a34cc5e90d31118627b846098df36dc0ab4c6789ae319a635c4d705fe319e087816a845319c43d182290a16160c5e94c63821e437a62ec3330695316e092833c98470c5c0e08c2298b3004c011811a98ab161c2ff4c518a0e3fec34585f50d8131361868fce989710cc31f8621173d31262188460988f0e446c14c4584ba0a9a621c4ad02ed31063e58680987f0dfc61ec501082930ee175821e9873046c1474c358b1601bc0f34c318872131a363c5070c861b1c7fd427f84fe0bda613c3170382045c1474c238076087a60fc62f0d291b663b286d883bf04d40ef4c1d8c8e1e8a60cc4891fa9305e32681370555304e2739136981f04940bf4bfd86362f2a5fcc5cb0efd2fae31785dd0d292f9631388bc97bf18a40de829497b7173411145818452178c2c04bd78b96425a5e9cfd720412f3e0dd828e979717243444bc786fe10625c7c1ab171d2f0619f890097770fac7a94bb38cee080417b41c3862e070c3148290975f140487b46eb8c8e090a072c6eb0d01034e07280d281cf039c86d441f822e107a5d5c2190e1e1b925d3c36506f12e8e19d8b938a0e17bc7fd407380e6079a08ac115022e0092202c33b04ba2e4c8448647170e0a2c2f185e90f460aa4155840520c6008c09d4b4589322d12102c2eb05ba0bc41024ba185d60b741484b9f84c2185a5cdc291052601240e54b9783b6287a47ac8f511f2152a5c9c2610c42406a5c7c25f00492e1e3148660970b1b7c7e38180840b3f7c10282f697030d541ab83be909f0d644274b7d9f920d1a5bcc2011c19) (ReplayFast.packedGroup 6 0x14c0009167034a15ac2d78ce680a706e48b38001034a014c2b485af03d232c40a18c2502921bfc5ff40538372459c0f481a5014a147435f858d0b5e455c2a681bf037a109c02985930f263fc43a18cad02863082029ccd3186600bc1f180530fbd1d1e2c987931fe21d0c5fd813d1841109e8388427195a33042218bf4884f109c3af87990f164592213c42707c605245fd46bf8a3a16a405281b90002459c0f48cb119da45443c98ff1028630940a48bff0d7e33143a1c02f1d3d1afe26184b120aa433c201451da2ce14740f091568a3b06e48b381e90a3a15940df81bd197a335c6988443028630448388c368a3b147405281b90002459c33b8671034a16bc67b8cc51d2a00bc39c879317323fc481a83d922ea33c22d7c6770cea0d5c86d451d8002459c33b8675034a33b468e83570b1a16ba052c1b90002459c0f486770cea06942b691570a3a02946768d1d06ae16be2b2854a814b459c0f48001037215b48ab8299034a147433b867505c20ba42b885af0d7e15942a5835719620f0c05246bf997a027c0a182a5186d16be000867709860bd425c84b1034a32446548ca106ae159430a451d8a3a16ae6568cd30ae2338c0a182a51841147628e8429805e0f8c43141b98002459c0f482990cee130c33a84b1034a2d9c5a98b5b06ae16348ab854b16ae15342b28569037206f45b58b730b2e1e4c88f87ad16be0ff41f1842919aa16ba214c2e105d219c429484290c3a041c15a8ae08853186c2d58a3680030a64214874716ae2d7c14c842916ce154c35f85730fd61ce43c9879116763fc481d9149000215945b540018ae619dc3388743229200045b58867043a32123a3d16706e619dc261867509720d542b5906308291afe14c8c53085310a48b784290d7e337c3a3875d19fe3b8482a4cdf8d7e455c2b690e88d7f459c21481e91972015c1b98cd3005e453435f903b00ae41a42be8d29054a337a642c3d90bb510a61cf91290b2d023625c8355034a15ac258867709860bd430a8c8507620234638865d076e32040ec855d07b2028e2148794811b0ec48ab858518fa013480987930d9205140a58c1b17da03e403a8283023240243cd816502e202341058b890052028a8bbc02f00f945d610e85daa2e70a143165161a2c2164a8b8c13d181945be1cc8cfea2db45ac5b351678582459a8b5c3a519fd45a68ab85851a42082c02a85131939459e14c81f6a2cb0524606514d853201f41c586a9229902961a580a4a2530e7c02b9128a2c70ec4665516180aa1b128aec3eb06c5456e0a18c28a2a7050c61b4ce987462d7a66fc1431865333e3548b5698a72d9c1cb8b5e853307ac629915322b6457414c8cdf0b12455c8b08ccf074633ea66fcce905330e2c37386a9229e458c1c88c2118ca0a6439a87910cae337c2c85163a29e31a46128cc50532154c857457b811e15ea8adcc53071607bc0f582e905de456c29182a8a2c30e9c1d68ccaa2b7454c629915b22c20e5c1d18cc4a2c3339c1c88ccaa2b70e2c3544ce9a2b633a41d68ce6a2b70e6c1cb8cfaa2a7454c8acc4c3097220ca6acc2ef05d20a9a629cc5303de07ac17482ef054e07ac6ac856d0aea458c8a74d59a2b21cd48ad8d5922b607ac8ac903b22c241a4634516183d607bc17482ef22c20aa28b1c1eb06ae00fc33b8675034a455c2a58c650ad206f4640844320e22fb28b0c3570cee130c17a84b9096206942c486e70c2a455c638856918ca10f4640515ba2ba456c0448522a2b707ac0f7915922b61cd48b180ef22c1458e0f58c6900ba03bc5e151619fee018c5e6515f98da018c673515d85de0ba40f581ef0551456e17482ef18be0aa481d867709860bd425c84b1034a456c64c86ab19220d5c2c4861522ae15a4646843d1949456e81d86e70d5632428acc7910b2e314e8a98ced03d6314c63a4d258ad234928abc6770cea06941aa856b0a95454e0f581ef0cee130c17a84b9096206941ab915319a6455c69486150dce15a46888d25887a34928abc1eb03de0ba4177862f0551454e1ab867709860bd425c82e909620bbc0d2856b1fa318541544ef386ae19dc33a81a51de6152c2b685851fa2404c66d4ef38aca15a48a885751de632028a8c78b1d2a34c28a7c5730aea31a28a6cced19a60e4c5b34cdf8aa6154466f402d80b608bc016514b858631728a4c38d07c6155c834800106c500b62ba802c85470bac1515147821e345c6334fc1863613847e0514580ce4452173c2ed05ce0a9a88cc9e30ab21b2c38147a187d600d43d09118a28300f46fe513f8c9a191c581513d8d462c3289dc4b50a3542ce18790b30695079e03481e6a26b05a4897cfef0a2944b6626873b02fd44ae51691258e7620d286ac3151795420686a8418880b0af420246cf80ba1b3a134c2ff2101058e18f8268806f00dc0b14cc3860a4492070c0e11985448617880270b520b7c1125075860641d2122c06d048921ce1848872a16b01d485a511788de43826bccd790746366276fc2911dbe0a3a840c3092101444e00a800d0181440627884f309de272287dd0b9220543de25c8416a1e7159c1b850eb864e20d2873c4b90986106a872c50108f1438603a8388a1b716342a550d596920e223d7c7af0b21434e6b583911ad943067ab83931eb542ee83690739af241cc6cc50b98a5e0e22859c2e305b2))) (q (q (ReplayFast.packedGroup 6 0x14c703821101e22e52051c03f00020fa40d280a30b5e15a402980010396329469b812317c61ea40788bb08397028c0e5843d1a31072e0298001098612e425884bf024610f464c8bd50f5203c441f40a381560f8c2d483570532014c00086770cea06940e585850a9615a40518c81077610f463843bb990201ac1dd911508862fb2051c57507c6028a1f4c06b07bf0eec04541d58b5202ac14c800116ae0f8c0ea40a381461e2a0eac60b1425071e05581c716ae0f8c2ee85a9053200040e5c6051425071e05585dd0b520a640298001038e072c30288670a9e177417982e903aa03ac1268bc9084a00b463241d58b520bcc1708225172a0f9c1088a4e839702ac14c8053039615a42ee85a9191a181465283e315f60eec21e8c98839702ac2ee85a906ae0a6402986770cea06942a58c8d0c0a0f8c1c08afa838f02ac2d48cd307c6327466985dd0532014c3028afb07763444692805305322bec2ee800105d206942d78b6518ea3f8c1188a8683470a0c0e341a1845608c42128b4a82eb18dc428412180aa36a2055c05d00a619dc33a8671034a0a646738ccb06ae33fc09080ab1a0615942ea8fb90b5e32542b6858518da341c11891330f221cd40ea40ab82ea072c02980011a12332c65a80ab0ebd05d602e8ce719fe072c68481210416332c2a98b3700a60004335843b18da01dc14e829f18523434307857102ea341c0918bd100b2163c3c8879921c6429c31c845108ae3c1c67d83bb22ee2d7a0bac5710c1e154c1a6859b10ae421c3c987910d261a4488f852d21c643d42d881a1034618e41ef83e90cfe05d221dcccb19fe154c029872d0f263fc43ef8b9d192a00b40768bd08397017467383570cee130c33a82f5097212c433881a50ad216bc30a917305d20bbc1544121999601746738cff0aa60a640298001034a072c5ce84271a061f7c7f88793024234242b485af094231b2090c1211995109e33b867120c1072e6658001008a42140e585691a1210ec1418426887701746738001008a072c2b48d090e0e340c6658b370532014c33586710ce632d43d684830cf628345148a150776126c1ef83e909322d7c5108a1b09e2050c21d877108bd1eb66848ccb0ebf10f467d40ab992a0b8433886731df602aa2d9c0dd082d095626184b904a9149e33b86711d3906c626190f682cf16cc3ca405d80ba0a641b98053000219dc33881b119ae15942ed820b191a149c66983c3213619d433887ad0ebe21240b347ad8cea19cc4268167819231940b380ef17911d7e3518e0504ad149e3388673141a283c35086a30a4d06c602e8cd30a9e15cc02985930f220dcc00084c3097206c43af8c6504ab048c20b405d8f5a095414c800100ba219e1f18a1280bb1eb402e837300a6000417082e90ce219cc50583bf0886342432e886389360d2c1fe47ad84aa1bfe2d4860a84ab0174029800105c20ba4338867304aa325421f844319f6342432e86ff1969095602e87ad04aa10fc68842558002130c25c84b1097e10fc12a87eb9a2a1c1c41f47ad80ba0a643d687eb1a3a00043838ba48fd7041400082e10962025c1f28177021e24823d6c05d0f5a0954221851c8f5b014c00082e105d219c4339865d0f5a09543f58cbd0dfe32823f5c05300020b8417486710ce61c1c5c886ff17191eb6029800105c20ba4338867319721bfc64e46c5a0c6426a28ec0011a621c1c5d841218ce20fac33d8a1480bb014c02e851d16be015c0178cff0d8a048228ec05d0a3a1eb40008eed00a633fc6818d090ab615cc8a887931fe21f7c0788b9c8fbf00d48ae47ad80023bb4684805305c20ba433886730aca019464a8cb5087a33ec37fc34b01570d141fe849b13ed017628e86ff07ca0f8c3d6805d01561f7c5d28b3b00ae2cf409047df80021c1c65e8b6b0286433c61b40ab80024514055405d87c60f943d6804906e60f0c3ef805d205602ae0788b8300c229345d2405d87ca00047768049015614d40e580b701de2e945bd805d14991f7e0248001039a15940788ba88f5b000403282830aca071c5d480b702391bfe37f82990ce6000450b8671142a014c502849b0d422842055c2f30986020481e80ab01de02523afc37321351bfe000829900a628141b983be8a3b0a641b980530002300c37f8a050a3a1d7c60483c1087a407c60a475f800219c450a8053140a19cc32e8c150c3627bc24d82c307f91bfe00083e307ca1afe608870716fd14766018bf500020b841748c0d04aa2dfc3838bf10696182c1a289fe87fb423450189fd0d422802032c0491da9014e1c5806507fa0764029851d07320e4c665451d96be0e345ab405380ca0e2c1fe81d900a62d6c66283a519cd0ff61c586a90533000426184b107fe1c1c1fe40a5a0862d7c1cf8ce680cb029403284b900a6130c20b40a58716000470040538716014c0dc80a483d308c44f441b98002427a029c0530372334c0dfc1a50ad616bc63a800122d21c2a0dcc3b100a60e2c3548cca814b014c1c58cce80a7014c1d183ab0716000484f8b5e80a700048b58b670716427a000c29922ce014c000858d22ae02948b683ab19d102965ab916319a50006029800105322d6c67683b119cd014e029800119ce06948b385af037a06fc2b480a500a606e40f4851d22b632d228ecd0920e2109e2218c02814b02940298cca814b) (ReplayFast.packedGroup 6 0x97418b8fb283470c3c8a541a1836a088a0bac35706aa4552091c35706b2142409141678dc61d9c223412381b6105a090c3e71b6103ae2f7841481a319cc27f8fd681470d5c1aa83af073a3da203ec0f11bc2000c1068f3e80cb14bc29c85d880bb043c48d40538422144a016c4e11a4500a602680010d860902000c4bf097219d433b800100a600b41aa870b0ad6455c014807d19f6019465a9055192a33fc051858d20c6162c67383751a1a11dc02e40a3814611fc0a78b5e814731b4673915f21f21e0468685831a0d019603e802919f6000401687b90ad60a140328d090882300a046c64908ed01f603e802d00020b8417486710ce6218c354407d80520004016915700fa162c686867706aa19d42b590631a0e1c2c339868f20aa0dd4513407d805233fc0148001005a1ee41428d0918da014c2a8872d0f221aa41db822d19cd0156513802f8d422892014c02922b200b41dc81b8805300b403e80d1005e0344000802d0ad600a403287b9050a01f4029805519ee2ffc2a8802b03aa31a409e829d184901560d2802d0ad616bc0688029011a034402a80a281a30004016807d0e16082c8ab805316b616145a78b6716de0684703402980fa00b42b583550cee130c17a84b905d212c417781a500522d6c2d78fd0805301f4000802d0e16082c8ab856b06aa014c33b8675005216348318ced192232c467a8167202502ae0b2819a805301f40168029005f06fc676402980fa00bc029800101561c1c01490a318d100a601691570ada0004385820b009a014c0d28585005203446448cbf02423182068c3552146317c63e8e07046a2f0c0a18149029e306c5f68c7108de0912055c001005a1c2c105915719e2328463c858500aa144c696407d86e619dc01683550cea15ac3628053005a455c03e8b67005e15b40008d1d0e0e00a4823407d805e0004029807d00ae02ac63c87070052417a055c0570147014c3d5402980a600a4051407d80a62d2c03187aa805f00b48ab856d0ad6014c00084c3097206942d4802f00fa2d9c2a780ab16b610542c3837b169502ae5a782f305d216bc2c28b4b0c0a2dbc12481e880fb0004016870b0b520bcc170822500fa130c25c80eb082d01f6000802d0e160ee405d81d8805f16a403e802e81472e948518b8880fb00b42b583550cea06945a8860480bb114c50c402f805e01e4016915700ba0e041e3405d80a60004505402f805a0004017870b0b520bcc1708225076e03b40d8402f805a000426185a903b21c2c25880bb080500b60d2805d005a16bc2a6807d014602ac029802f0852334a017c07d014602ac02980d1034a017401685af0a9a0004212822b0146014c646802f195a16ac2c98ecf0f2900be05580a3191a01f40d2805d005a16bc2a68001084a08ac029829d053e338c2b88e070e8e082c0d1402d80fa017405180ab00a600bc2a78123191a3194016805517921e9c2088cda824702ac03e80530146017401787431fe21e4c779402f99a631d4017855707c605d41b140d181a21d0a03ec05d06ae028c02986770cea06940e38cd71a3a00bc0e58d2d0b0a152c2b48d31024631e42ba805500fa429c3cc8e9483ab15d48b04123838e069433a867700ba0d5c0e58d2d0b0a152c2b48d310146335c0178d1d00a600040918bdd00a201f48538799087a15740ea8d148397071c02e800105e60ba42ee81cb18f21e7c21241cb838e335c68e85530146014c02a87a71941071e0e3805d06ae028c055829900a6000433a81a50e0e159429384271f7216bc2c281cb07ca2e945d68b8d1712154c3a041cb834a01742b285af0146014c66983df191a319402a8780838f017414c800105e60ba40d281cb19ae0f7c2b285dd0b5e323412481c718c9072e02e835701460a640298675034a00bc0e58d1d0aca149c2138fb90b5e32742b6858518ea3484090c2310241072e051802f00f2017405581cb0792014c2a990351fe21e4c12a913107d109562a9805304aa1cb463c425580ba028c02981a50b5e15a4698855d03ab027c32d82a522a632f20e5c29900a60004502405d814601e4055829900ba014c0008cc50786072c6788707200a2e620e5c05d198a02ac051807907860a64029800107c62812051c05d01462d6c055805d198a33b40ea8cf100a6000464881cb17320954634840101d62f3212ad09b000209520e5c5530f421ea40e58cf502462f320eac05d198a154c055829900a6000438384271732082c01a83e50d5e1cf47f886cb0f2615645e681cb024644c467a41cba29e1ce2051c0ab0002028c0e581d516d62d5c38383e9167615bc39c41d587760f7c0ea83e91a2a069433a867706ae34b42c2854b0ad210f469843e986ae02ac00086770cea069438385650a9615b42c2873917590f7e1ab86770cea069466b8cdb0aca16142a543bb8532014c0d283bb19ae159421385af191a082c63282311c0d0eee2b780ab00a600042a981d50b1e1e4c7f886af077610fc21e851d1dda1afa1ddc001098612e425884bf0fd50756035803f00020f7a0e5c0a306ae02ac14c80010cee0bcc33a82e9034a347466987070aca2e942d7854b193a0f9463a85851a4209240e3c23113c9028e02981c703aa028c66980ef17b203c464e87a91749028e0518cdb00a6072c6328c8d0a9e00b42088bc883970004212822b191a)) (q (ReplayFast.packedGroup 6 0x16cc62c85468b67064477e882c8a8f108423486a10a8e3bf4466454788d205e435083570046006c1aa8b81093204ec1e18547021e0d540788daf07ca38ea2a3c12d1dfa23ba29ec50d0247048c0cd446981d203ac17b88e10a8e14f40758469024620c2234c0eb116e0954266850d0046004c0bc85b308d21abc078819b06422f942748677823e05da2d9c4f306ae0d541df84990b5e23ca29ec0e901d60bdc29e88e08b572df4875454781d203ac17b88e10a8e14f6210853c8a8f03a407582f7032a203447085470142153c437454785ee004c00f85470182153e1888efa8a8f03a4075835706aa37746ea8de3072214f646881751099149e187852689db123c229446991321a9446842f785ee03a4214884901d203ac17b86a110990bde07480eb08520bdc1ab835906aa05d423486af01e203bc3db83fe88d3233435088d085ef0bdc30580e885ef03a421480eb05ee153c234425584aa243c35388b684ab1a9412a4469901a1a8440342f781d20bdc21480eb08d2243c3528191116111a607586a10d4e064445b42f781d217342d4842901d617741ab82f70a2211a435088310be6420c43d80c30656060425dc6ed0dc221c2234c0eb085214444878869105a0cbc18483572106030c209c181069719dc37642f786b20d5425583ff012e13b4286835706aa0bdc35086a7188222dc30c82bf0cd2198423480f10786127217bc4d1121e21a4416832f0d4a0c24458816d0dbe3f1c3e6817f0d2a0494317833103d30afc2d540e98dd614f42a185ff01d2209c484832f03d20d5c1ac835505ee21941a587b7082e0ffc28084fd012e23a4051841310020c24268912502d9104e0f4835506b20d5c1a587b70a8d0d2e29e854301ba17fa17bc53d0a8617fc0f480dd06ae0d641aa87b701760ffa0f4c53d0a8617fc1ab835903d213f42d94241800208820f4c1e90a8614f438384fd0146104c25d84ab0bfe090433885430a6a0ccc18a90b70bb207f417b834b0536091a383c53d0a8617fc1ac83570b651b4e12080a281d30d5c1ac850901d2105a367c4d10b611b2e16090c28d8b14345f2819a8d6f0c3c35b46af86ae0d5435790fd07221afe1cf8d768d5f0d5c1aa8f69038e3e4a349c34303351a46633810f18dd16be24585af21d51a1687588ee8cff0bfc24785151fde319a33bc6e118cd19ae1a090288c6f133c26688b10852227230ac8a3110205e4011801b002604ec08f8111025a38fa122c35706aa09141df88988b6314547f78cc28b5f3fe428a45ab84d63bea2cdc32b2255163e086815281d70d5c1ac850701d5110626884cd0fe50f060008bb886b7172484b40a386b60f043fd80130046007c00d88f9088210a446a858b10be0304050884302ea231c051802300260d5408d835f1b61162e18f85cb0d090d6e1e087fb06b6229c05182ff0026008c00f801b11f2110421488d509b605ac37187670c32210c0ba88c70922383a2b7c31f1dc90f062b78887032a229c15a8441117a0c8427480a306ae162c0bb80ed01e20f0432e8e611cbe37d43678e648b1715bc0098023023d15be5f2844088531394214456999de147678184488883210c0ba851d088223f424e828b19a112fe25f90c11ae511061ab8355048a1104463455da1d604b4655454f86b20d54273854781720ffa28ec35b032a1fea1adc51d0a9e21e42a38efb05b20644411832b06b613e45c989008a8f14d42a1853d0a8e23d22a7cbc10666064441184f9065e0d6c28ec2c710850d6e1ad888701460d2c16d831511fa1374896912b024a2edc472435b90860c3c13740a5866a40a2051c55d0a9e0294051835706aa1edc07783c2814b150c29e85350a8e23d405188c7048a127427488fd0686433466840a382ba1474082835706b20d541ad8111110e0c640bb80f10786231c05180a521da127228ec51d0222221a28ec51d020a0d5c1ac810f0ff60c640788177095620ca28ec51d0abb043c3fd451d908605d40828111110e0c642ab88d9118e0d7c28e455789ce02e40bb451d8a3a0d546bd454f832a229a28ec84307820444443813d02920d5c1aa851d118e0b14860451d8046006c24c82c50a3914b619081768a4f0ae4503451d9d52062c09d43c186ae0d5412283c1118d144e2728cba89870c6c14944bfa1a60e7c1d58f5089730cc415344a1858a06d414a4457818605f2229c10f2269110604483c4887701e41e2442986b20d54862442789c2442a200c4bb0a350fa61ab8355077e09141f4819911310fa627e83e909c6146a1f4c24506ae0d6427e84170fde0bfc06184fd048a0d5c1ad8193103a0c9c63386df1f8e43ac0bd8f6511850f7e316866887773cf476b82131b91095635088b0848b09141ab8255071e0e9c1d08f9284ab09141ab835504aa3db41d68f6884ab0e6c1ca8f76848b0d54122825486f713841bac4fb0a350bd60778e2885330d7c44e42858da61c6212ac35706aa3dac7cd83a31f2109161228f7507223e92122c397071a3dfa120c8ab0d4a2422116d06d073a0ecc1d48f6c83d3150c29e85350a8e23d40ecc9090d422412051c0a306ae0d54839835706aa07641cc83a51ed507661ab83551eea0e4c7c841d589be443a0e5c4fd109d028e051835706aa06e20e3c3ab188d06fe0788dd6837306e46ba83951aed06e61d0838f1b05028e1d480a28363) (ReplayFast.packedGroup 6 0xce01980a7206d12f625e840908ed0a9e1bf873883570bfc26d816a82330ce46224019854e006408c87ef05b2069c0d5864d05510a9e15e81188227196c32b8294804310c408940198232069c00c802103560af43f782d9054e1f4e0c9813a8c5b09441a3454989ca36da11bc237046a3c4229fc2c11b8114b6274852c86930cc41a48dba89731374675868086930d240c884b88a6f04443f944d99c9e394c21e8e4a8973069c00c802103560cc43ef81a7035612e20d2c4d91d3504660cb8807032e06640c981a50042004408c85370fc21f943e98803064e135430d85f90d461fd440490cd0ff914de29b887d034a222c38b86a3112114de29b8549034a18b467786df1f8e14fc30d88ad105243ac47584970c9a198c16088448a7f14dc2a481a50c5a135c67786e30ece437c36f8fc70022006438b853f115a227c40988b3092e19346708e890cc6051436982c10116353229fc2b51cce0b043f48844834b109c24184970936200400c853f071214dc00891030042047c0d28079032e201c3f941a58906200400c853f071214dc00891030a92008421c811f09c219c40d281970a2e06640c9813b100e1fcc07880ef000a002426383cb0ff6056426b880d110a21f4408843118d613dc09686df17ce1ca2406c4d7060a33bc34886e3056a09c43b390df113d1fee3f087f50fca1fec3e94807821e04443f048019106230408881990326225440c87fb856a15723a3c12d0e8d1fce3f987fb1cee0e9473447fb87260e6473547f39a8a350c1c68d468fdf004401081ab034a30e23f5c15d0ce20c847ef47e98d46212a3efceff0551169e2db87df1ff612ac25b8ff305ba169a3efc2d905ca3fcc25785a68ca319443af422d845a354c75381491c7d08b61168d4702863982116c13f027a35ba0dcc22d037242ea3ecc50106fe420a3dccd1718991eb627984d1092616c23d5c66d09aa1c9a3d4d0eb0f4f1bb43708c6a8f43134c643401d803a005c009479f89fa1e6623d84ad0a351e2e15a87468bf3437c2fc88348f030dfc87247718c8a187c2fa875e803707f400d82471fba032410f475f8a061a5a3aac4e9212e22f438c8fd48e8f0c9c2b4ccab02fd1476087851c86af13fc270868b06ae3fea089c4d7022615a23a1c12d189117e63b386ee8beb17e42fa83548e8327fc51386a314491cf634384ab09661a2c7ef85468e733b2c849472d8c4e2e6a29ac539057a097429d852f0a691c6618f8a4902c63fcc2df835486af160c7f9859d06ad1c5e323885a8e1716742c283548e0f40c431646d38936197a05ec367017a0ffa363c43109de117a360c2ef0ce20b84000828f0c591abe279901b0a291a16023823306e218fe2b385fc8027004c81e463b80262e3a31bc0131fe9045600981148c57004c6974615802633222fbc0130c7d179e0098edc824f004c09340e78026039a2f0c0130c7516e600985f687a7004c1e945b380262d422cac0130d8d16060098c5081a7004c0694205802608122a5c0130b01151e00986c08a87004c430436d80260db229ec0131f7114d60098b5888d3004c2f3445380262d52220c013224d10a6009862a882b004c2dc40ad802602b21b7c013209d0d66009906286af004c81043558026152a012c01300490a06281871484ab0af4806424d80820daa0eac5e1055503a600082f305c2087c1b780e882d3043c0b441cb870a0a02091c2eb05ba0a3a05ac20d0b2902be00980af016902c600980b1189d0176088805c8047123c01140c980261594064410b801e4252075c0eb021637841f18dd682170f9c1f58f7481d73e9c6f483e51f01028e06c819a80471224572401f8ece1d5200dc1fd0499004e085801b003e028c07582550026007c08581228027008c009832109d22f9408f81d502ed006e375801b0396042c36941d98c9a1b2a085c10b0322209c1ab801b0832030c1ac84150a0e24243ee86ed0dc230c40ca8801003e028c0ec8cbb06a90ae619882b887d302dc10f43559986222215cc2b91be5076637581d885ef0cbc41a4241858e07e2083c315020d084e06e824a83ab006c1ab80ed083105d6109820d1e85042e00d860881d30bcc12040d1872e0ec46ba401f8396006e0ba80a3032e042c074801b02ea028c0ea85cd08520bdc13484df0b52009c068801f07d20d54458882d18ce1b7c7e384970d090d561aa835909be0ffc04b83e90e2e1b7c7e38441116e20c4875849711e511061f486a3102e0cbc41a849711450bde08580e9003605d405181d509be16a401380d108521fa440386a31019042e0ba81990145007e0ba81930145006e0ba80a307d20d5c1ac85190a2e007c17b810b003600247eb82e105e6000410f42f781d2150c29a85db0c15007e0ba80a307d2145c28c80e90036004c00f86711e1e3f5c060800885330f946f542458862043c127872882eb03a417b846909e205d4352824508821a8414c8195100e123c2d88527111d0a6607482f708d213c40ba86a51dfa091622080eb0046004c1aa8255113a0914241845317ca062c4408817023e044430a8e6b0b660a62229c7e90b6222042298bf901422152220c441032a18da14cc299113105d623486a505ee14f40ca889d084222640ba883a8a7b11a435082f70a7a151c77e88dc8b6712645c045478842151c3f781750fb1151e23486a10a7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c317845d0ede1d94223810502222234481854317be211a1f7c2f3031620ba1abc18d11690bce45e90970ac20bca135c18f06a60d440ad884d09ee04b440687730d721bd40bf82d10eee132c114c7f9032a22920c7c199031d069e092826a831f198c1f788a1034e225c243834d06a6063c3f3815909ae043c22387630ed63f1c3748357116a21c46dc816b115e214c16484e1045220d440a435786a60d4433784f50e51063e33183ef1142069c44b8487031e20543ba87fd116a0d5c457401f8b52186400f4663892e06641f78663116a1f8e86688a88cc70fbc0cc835306a219bc4ed889b1152065c0c987e70cc6205426d84f90e521b7c43a88531e1e21c445747db989a1374708466382b2056c27fc7e703221f521f7c19707de13fc331883f0fe1198e27f819709be198c1ba883f109d198e27f8193032e212a27fc3ef09fe069c26f8491117513fe27f84fb0906146a27fc48307de069c4ed84fe8c0f181c30f845289ff22ec24688d287df065c1f781a71196124440e43ef87de43341f787db034e13fc2f7871b106e146c618858921950fbe0c9884907de207c0d387e309f2198c24887ec8fc7124440d466385fe0564269866f06a60d4439486df18cd0fbe424881f09a60d4c1a6866f06a2212c0ad84f90e521d8c2228619088e1c9c37686df06521f6c1a1883f07de04443f1864d057a198a424c81f101620fc0d38491119d207e271910b0fb7125c3ed881f11e2120c4268848909f21343fb481f832e125c241881f107e1fda40fc81f032e120c4268737109720fc3ea481f8906125c4738193109a209240ec83f0ffd204e27c8728901f0dac1b4800d2171149629284468fb7204c35187db092e203c0c9884a901f19bc1a9835102b2136c43a86df03261ca427a881e8fb7120c407883f0fb5203e0cb881c8fb71f6c3ff818f10491f6e787880f031e1f6a409c66f09f21a8c0ad848306a60d4426987290ec6125c426881311d9007e1f6801f0889213627b880d204e43aa425c1970fa921260c9882e90530bfc15a8fdb1459207641f8804834f064c42481a7032e1f5426b8829069a0d4c635883f021e1b8c2448767103e207422648499052069c0c9882f0936442c27086a31055211630c84449087138428d484198b6117a41fc34d06a620ee26b8839821e059c635482d84ba305a414c199034e064c40a41a7834e208e27088188eeb13e41978835091220b21f7c835114231ac3fb41ab8eea0fba0d3c839034e06ac3fe871711e11ff627b815b06a60d4424487ab1051069e41c849b035619b40ad835306a213e43fe812d09aa1ca436f8871034e1fda3fec4f9065e126c0d5866d10461ff241cc49b09f6146c419c37f0f6e03bc1e347fd82b60d4c1a884a90dea05fa0d5c49b0ffa23b427d851b095a12bc26f84e311b620140878199115e0c9c0d586df0f9a30fc84988270bba18bc486883189f21a523fec49b221613dc2648489101a1ff43b7482d8dde1ae440648298ede2032413c6452125208e264910a903b186432286d29033126c885435789ee20343b986f506420d5c40bc32310691ff627b880d0ee61bd40ad87fd05a220d2409c483069a0d4c22284470c32043c45e87f690233a643bb480d86a60d3c096845e893f0c3c833444b8896127c227480982e23bdc08f4375892e0dd2261c25d09851ff61a883530e4d17f627085fc82eb37940ba47eb832626fa3b8c0ef08310a6e088810f128d07ae0f5829a8eab15842cf8348803300643fe40df8032037a00dc0190035091e00c82468e17006438545f5803217d238cc0190e3118de00c87548c5700643b8435780320d5a29ac0190a6902c600c80b0815f00640574615803218da08ac0190229178600c85e08bef006431545e7803218522dcc0190bed16ce00c85e6824f006409344bd803212f22cac0190b710f4e00c83d28a9700642d9454780321652179c01905e5034e00c80d28a8700642a5453f8032151a29ec0190a8511a600c853c88a7006423444418032114a214c0190881105600c842886ab006420a40ad803202b21a4c01906a9009600c802480bf017c86e41a789c6442a00cc53f00320d2441c40198fd60064404833b034d1fae40687eb032e0cec404480d908a0d2441c880d0d4e065c420480d869220e442280190d4e21020d3c28b0c8e30740d3480990961a94420480785fe3f6c635480381422eac43a4033811e00ca400c0b918251ff618a812681c718242ce860a81bf038c06f80250c2a3bd23fdc1f7007e07c2005c059011e002a3fac263217d1fbe320826505551b1e190905083db07b4045429b807e37f2081c29d0536040a123c6150679006e19b81fd048e078c338831f003602b40b08cfc80370c7c338833703fa4484807801a8b03398c09e8d7082eb05d46e540e7866e039a25ec2bd0b0112de25b84bc8d8319d436044b3890a1b1a05ec4e7017905a626b8168880312cc20041c78746071a151c2e305450c461888c5c803b003c00e47e983da4502102c2e5040917062e08b788c4700045a3416f861205ba2f0c67117a506a618c8ca281cf06a40734581866e17821e9c50107a509861768260802300443114229863e08a2179c33b0b01081617982048fcb099430b47e18a0233623efc3190aad069e0d38cb68e7302ec5ed43e98ce23b12053c31d07d1) (ReplayFast.packedGroup 6 0x18941e9406f823204dc037883c905f00fc01e8123184520b602083708b470dfc748837f0a022f1c4158ecb0b4519563478a9a87db14044158419082e3b2c24083ed0caa168a415c37f0f6d1fd609987f4904b16741e9482196161a8458647e78fce3d2a046c4ad0956023240fc3bf078e0104879414f9fd635940a7814d1a7d169629785a48d9b1934366459f8b3e2d220dac1b517423f6240ec98d0d42262a40dc50109320dfc304860b1dce17ac234481593421a844cf43df88b20f7a409ca850d422a0a408cf4f1ffd17fe73e8d8f027a3ae22d1c5a30bfd0ae609282b8844b08942b2821e901b078c09c9106860f0c1c182895c90172aac3508aa890132b843508ae2900b0ecc1d38d768fff124c35747fd8ffa1a943538b348ffb2bd43508af28ff3257c4388af68fef0efc02083c68fe318a433447ed8d52088a3f3ce5b08863cd23f1c95319de2a7a135c49904d51f6e2e581630c07162c30f83578a96180a135c50106fe0d5c13547d982c232ba3eac5ef18611dde765848087db140c1f64775827204cc0124773857a20b2366c4ad1c05100e1ff86cd080509fe000827e8d7f43f40e386bf1ed119de25684350ced1da61c2864908f9089e01e852c8403080411347518c9217ac0e5473d936a1a844d9471593a61b1e35089d087d317ac304411f802e003408f40fb82ba07f440480fb07d11ad600b83888b8317041a446b195ce1a9459545478a662f821a9c3290a8d063e1a991028017063c00546ad831e1ad234bc18f0d61179e0c786ac83ff07fc2f3468b8d462caa1f8c60b0b5214f41f8468593b23d3c8004663893619a2323c4d50c3621aa30bc6210c52152a2f4c10f2259178e7d390331ee9151e1928a908a1f1a844bb450789a225d227fc6a10d4e2baa261cae90d4a2cb2226c6a116510fc6682868086a3058c283835086a7003c21c43518d1618f42a3422981b620f20c7c229031e13440ac835306a20fc433784f10e521d8c24784c287e311343758229121a0fc43b586e910e10fc6375844d121a19b411484ff021e0fc227fc18f0452143c261444d889a1b8c3b3818f091e13fa226c6eb045233bc22688930efe32ec27288df10ea21b42e5890689ff08a40c784c3821e1b1a226c18f0cde13c4114818f02b2113408784fe889b123c0c742d78c8e327c25a8365211642242f485e3082a0b5c1a4436584ca2f121a6c8330d0d0b8e3388cbb0efe0c6c31384ad0956170c2db873d0a7e0b8c30b86970bd210520c7c229031e0d341a986eb11fe0d94452832905fe130c26b8c67021e20fc37186e10906122424887670e62238c462844d0c321a8c47d88f70b16315c42e88770cd2094415983468b4f080c2f344c3831e0d9405582288573193415c43f1845205641a983510fb50d96114818f09ae0d9436f88711dfa23ea1b2c18f0dd623fc342836487df178c2d3436583222082135c37f079a30f2114c18f06ca09ac114848911c502f627380bc84530d940c783ef11f60fc447f86a304510fc60c783650ed10fbe0c783650ff219c427483ef04d61244462848911c602f60ae83cd0a021f6405e84c701aa035c21a802487df198c1b2818f11ae130c41087f904d6120c1f8868507de23fa342c15b06a60d44337881287e3425c2d488bd0c320d341a983510ea21d8c1f8844d012e041429644c3831e0d9426146538cce16e430545f584ea0efa140c3210502049c214859d0c6d0fbe28384e90ce205742fb88bd212e190c13a861f0c4a1d542fa862b098e10e400b80fd0a5a03b407883c921010d96247826a86af3b9c1df83650a9509ae13586530d421a140ca826b0ca60fbc13586530d4a0d5a363c34d06a6132c22343578d8e0414135865309e219bc34284ff02b60d5a363c7150d8e22a238ac68504d6194c278866f069a2f941ad82750d4a21fc0888bf709fd1b1e32986a504d5194e13586530d0907860f083488ca7063c0ca88a50316208427c815b0cde0d341a983510d4623ec45e88f70c320d6c331881087db194c38a8409090109ae342826b07da1b1c3b98775114231cc4734775814a1f8a3b9c77311da43344814773831e1dcc35388e28ee7063c3538769a19a23da363c26b031e23fc34283ed121a065435388b487db0fb484b86c711be172448346c786420fb436388d31796239a363c8bd0d8e425a1f6c3ed212e22f448388e70d8f158431543ed87b2063c1a6835306a2425c45e84290b5209d43318619088a1da43ab83ed0ee6238c36388fe8ee710843b9864311e11dce36388cf09324422363c5e905011a1613587f70d0a20143638efd0fcd1b1e0c787f90d4a202c86687fe8d0b063c3fc86a70d421f9c4058c730ffd198e0c784cb09a6235a27fc34d06a60d44265852484eb0c8427486850a5a012c13a83710ac61b1a1a7c65d0d0d09ae1a7818f04d62084261c18b0ff1117615e84c286af062c40a434f86ae13d41358353069e11743b6845f024a13fc331818b0d4a2052331c7d50a87142406d86d489ff0d0c0ca84fe88bb132c1a683530ec6111430c86a50d4213fc45e882b032222ba1f7c6a5115d0d5e1358357101609ac3ea87370ffd0d5e0c783ef08ba150c47f882f0d4e0d5a2a1c543031e2084353882518e620522a1c5430d4e1cdc0c688a88a87063c39b88f688bb2434415818f11f6132c1a68353069e)) (q (ReplayFast.packedGroup 6 0x2c7a2d1c383005e007c6398b21032a25bc2d1832b09e60cc432682bf1df6149c16d85df15750c2e18585ad0cda21d405086df0dca3104392870f1d1d0e0e2f0801f014a00bc2a785f503f618dc16181950322275448c83830b5a0c2c05086e518821c3c30c821b035a42ca31bc0a50c6e06444ea4637814a17d40ca81910c5726a471b89188beb06444cc45e1803e00bc19585e109e60294198864d057e3bec0ca82db055604940bf85b10dda1b8443a89690acf12642b345e1814a17842a78a648bc30cac27980a50662153c32682bf1df6149c0ca82db147a24ec2efc2ab021a049489644ed9dfa2c72017c01f1dfa00ba0f4c6e11b7100be00f81910d4200bc00f89c303d2338437686e10a9e29440ca8db912d907a609283310c9a07a2017c4ed0d42007c0178efd032206544bf89d10bbe2c2c24c80891c91177e21087ad0a4e2b222d8c4210ffd00be00f8efd005e13b600f8195003e3bf400f8191003e0cb42a784f10d4214d424785b1122e265c4de842109d916c6198864d057e149c77d82db0556049467086af0dda1084370896719de2aca2d7ca2d146d159e3268566834f0afc77d864d034d168e0c889c48acf0afc333453586fe126430580e3202108de0ca894280db01b411b8e190462385a288c58700e510d62108b0c8707266443a89188233265443a891480db3d14792822f1c59007e00f811900da1a943538b1d219a2c82036c06d076a046400f806d219a10d41c184cb0d4a2a2c55d896f105209443ed8a52803f0f6400f4289a15a1c2a13fc28904fd127e198849e8a0b1ff481243658c820d9225bc3370a69113e2b38706887710a431b43bf89ee16ba046c5770bbd01b600f81190d4a0a2c58f401f803e108408c850d0d4a1a9c036808d219a2a145878383077e0ed40cd43bfa19a2ad415a832503161f6c4b48a4b04a2201a046c28b161901b61bf8499077e0464227801f00da10ec24c837f0d4a14443fe89d3011a12dc13e8acb018626045c28cc28a070944414444f8932113c33580db096f2f1c2d18583054d10ee1928329064e268221ac32506522a2a08cc119086a2b7c8668808886b007c21a811908422b5c56a90cd0d422b6221ac499087604643fe806d86fe12643228827168a0a9c21a806d0fee129606a8024889f126421dc37f077f0f1c1df882d082b158c3054181865e06021f6c10d22590f162808776823304643af83b587d210a21c1cc4b0efe32ec2e18415095e152c63b418186fe14047e387cd030205fc0618125178e3b2c2ee8c1f09010d36356874c82570cb4197899a82332b7c08c801f025614342108ad5033609f624c837f0be902363bf8cbb011a41ec618412b95be14142108ad501b60dfc2d18bc7082e160c24c84b6823319ac281801f20520b6456f842115aa113c24c834c803f007c08c86a50d4e04ac54e90cd153104ae08c86a5003e08a414589a115162a6c27984cd091e14543c287870dc21d4c3b286db18d6250c45e909708522f9413a86190b5229c43d082b502222a140ab8499070610ea08cc01f045229d44cd811914f61a8453e90cd14f1046627984cd051629f41978a79091e1abc28a81250f0a1b843a987650ca224f445e9097085218642d487a114e612641c19104803f08a408c86a50d4e007c1458b2113aa123c35386a509e6133428683250d5e14543c287890eca1d3c092864d168a2c3c280835f076a186484682c10cc1007e352848f0516007c09584cb09e60c943578515024a1e0c7e3818101863b443a8842882572c7c26684f3064a19fc24784e9117a425c3578515197618642d4812b0f0a1e1c3c68acb0e3a1d4c3b286db0d7a0ad417d81110f420d1c225827d02ae094437c401f938a274c266848f078a145425284a307da20e448c88bd003e425a1f6c35d06be3b4c4df43c5864a1e143c686e10d7a31ac48c8be517ae26a44cc82b505f618b208cc2290232400c14590ff10121cf4247832b0d5e14543c287890ea61d943a78501024a14341e286a10c9a2d1456b835f076a186433082c107f90ed60928445089610bc09e848106e60ed21e2c7fd15ee19345a28ad906be0f142f0880b0c36044422543c58c321bfc3d04119878a13cc14585b107da2b7c265848f0a2a1e0c3c28fc70dc21f7406188331542330c4aa88bd085217ac08c43ed878a0a2c2d8832b0ebe22f484b86190c4a187c2d4848f099a13cc3578515024a1e0c3c28fc70ea61d943ee80c307da10a42a5864903950fb63d083ed15a916c619584f315c613342d888bd212e18642d4848f0d5e145409287850ea61d9432687a1168a2b622d8c95f091e13cc2d88aab0c4e178615e864d0cc111f643a8a44889f189431543c5845226b4266828b21fe26c424785150f0a1e1c37087650db6178422789a3109626ac0888275085212641c1864908fa0f140928c7e8ebf08a4768465190ea33bc41b444f86be17844d1884b022222f430c844e8bc32fe45f2899087db0dfc74883ec8a0714342f783ef0a061d7c782865105b217840cd484b922628b44d144ed899a13b2424c875145a28d2423c4cd0fb619fe33f8980907f29ec3508a7c906f299c5fc8a2a89db028427644a7894e111a419c77f189632ec2e1854b0dad207e40f8664808b073c02480450a59089e01d82268e1714c43854307a03a0c1c84841198c3e) (ReplayFast.packedGroup 6 0xb3c57b866d0616039c30c89610f823d9c3e340e7857a097418c801d0cc233943178461065629f42f980e6861704b42459101099a145435787830f0a0c8c195876d0f8629f460c89610c5e18646f9900d1f1e078c83b42cf886204b40ad848b099a19bc19782f70d5e1d0c376862f0eca1c9c33083db1089086e3b28ec6814b008c1da80a482db0cac2fc40a5803e00bc0118195014a192431b880b02da086c57b416d825a1334350832f0b622b5c50082c10112182c071906103f10296132827113f5008e017801f014a06440b681c5004509fe36f86e30ece0912011c023003e00bc052819102da443413f8271123909fe24584cd10921b843c285150dc61d9c36f8271048a19bc50142718582182430580e30b861104330861f06da344a011c01f005e02940c8816d038a007c01780a50322255c51f88750dc21e14886802308422b4406d89fb0112182c07985552089008e266850d004614520b6d10d099a19242fa826501420c24245816d0dbe1b8c37087670f0a14541388af70cda0912138c64909161334050830902da1b843c285150dc61d9c36f866f048b056412240a5805e029476841c58c4e1dfc15e85c30b6e070e2208660814b3bf405240ad85ee14ac37640a5803e029405685270386266431589d48387122c2668efb06620be416e81c3038a260c4a8821b8b5a1f3a0e2c12d0a6a1b7c3728fc70e1e20d4167832b04e207148688a9c838b02842d68c41038a086a138c70114e1071608682710f71070e49d8a3d0b361c0451940ad965a272452c897702b61c04548832b03f6149c1858ac0814b1a8488080ad014a182c07181c4814b133435082bf0386245c05286df0c121c043e686610bba2054317832d0d29070e19782f70de61f445f58608815b295c4e3897510ea0cbc36f8fc70f9a338409282bf1df60cc416d82ab0c5e19ac34a402f8fb600bc0c580ad003e00bc0c88265221a17d40e18aab099a09fc0ac8af70cda122c18e87f90862043c36f86e30bc21ca218ec5f515ee143428a87850dc2313408284a107f909fe2fa848b0c321fe4218851c83872bdc0c4c60b0b521f3a056c01f005e0644132818b0bea1a840568aa90c12185c094c31702be0ce415e825d1f1e33941488bb3038609fc2208128815b122c661810d0dc61b6c28480db0672062409281350262054405686ac84cb13fc574402f8fb6007c88084cd005e17ec18e867f0916065431b8af702b604b419782f70cde1abc37686f30dea1d943e880b70c1618242e385dd0a961a54218862f095209941ed824f088a041430c8fe902ed19fe0ca8ae88cd71774304402f803e440435085fb0cd6065431b867f06460cac0178a7c8cff1a84096815b09160c7433684cd106a1abc37686ef0dea1d9435c80b70c1618242d485c708621f3c3eb854b09522aac317824f0c422e7c0828c428cd7065457545fb8a1a153c0cd43e186863b42175c10f02222522149ca711986250a0ffc2eb05ba0a4a094c1ff0251025e04b83e10cd5169e5b682bd0b423ff45d040df8582076c3fd80df0da2169c68f45e18ece093a22ec62708b9168e1f38d388a571d94370848b099a10c40878169224610a61f0844681f7122c69940a58a9e149c2d1401f81f6007c33f852b014a1a943538b2108522c7a08bc64d066e057418c82bd096e097462585e1101a17ec1a48133097a326c08b80250522080c13f467f81f6007c29580a50d4a25bc63586df1f8e19fc36389c48cff3f14092864d0d96285a052c01f01f602943808ade89db28b455040a58cfe03ec0528b1f01f619fc35084ec8b5f16bc49840fb81f6007c363c0d9107919263248a450d4e2992324c6a50d42290a0ecc13703b106ee0dd81f888af0224079438394c61a9452042a38bea1a9c4c1423783b6430c154812508ae0a8a0d3c33720cd03ee00f852b0c9205940d384cd003e143407d867f0c8a141427988bd0c4a08dc352848f0706145207dc649034e007c3c187851f8e19fc32280fb0d4a19467e281250c9a1b2c51340fb8a1a141484b85a9117a187c31286190eca1d4c0b2801f01f601942ec87550b3a1b1c1c186508d8f1f740618b488ca319442f68a028d5b01e4079467f8e02007a112c31d03fa02dc112466ba0fa14b22f6c2c103b6096e04481f681f70c84338833702ba02dc12d80fb0a5910a621485ed0c1119463d08ad88c93069c768464593621a944e946378e7a1a9435389d4846f1334247851508422b542808499046e0dfc77385948beb2574350895e8bc30af4704447d88fa257a2efc87518d62912188c0dd1a35069e0ca81a6846f03745e341a7803e0ccc18880a5046e069c2ef81071311177e36389d4834f069c77e897e834f3bf419980a5166a1adc5648cc30dbe3f1c0d38ce08b4728b443a898e8623007c19980a5046e1a8435b8acb13020afc1888e3714c508de11b801e8a6b28b443a8a3c846f0ccc77d82dd21a100be0fe90d0803f007c052802f003e08dc54586a11dfa2a2211bc01f1dfa00bc11b84f19536124e3508a98846f00bc00f84f1046e153c29a8a850842124c2d18191102913c600f802f0d4213c40ca894089e313c4350801f005e13342a7853514623cbc4098875084244ba2d1c4f30d9e149c538402f899600ba21ac5ad16690e0e21a827d130100be00f8efd005e007c1c185a3014a))) (q (q (ReplayFast.packedGroup 6 0x19bc0ad815d14b619c417e802b0e621d9483a8501187e131c582842f0922025c393428187b22f9484b88bd15860194140861909a604442fc8b22861712248a34045864213a484e804485fb094452d416f865219bc52d8979152607ec128880302de16a43bf8ac285bb171c30542d58a961822167c62106b1060627c8180852740cc305423b895e41fa0b7c4db014205bc439421b8a7e1a7a10ccf771f4a0ea46c8418d9746008a0bbc6eb0045031e6398023800e008c58f8023000e031c3528ade818f064406341198c4e169c3bf40c7832a008c00380c70a9e27044b58a4f01bf0bdc39d8db8818f001c00f8b108047132c06380070232008c274856f14a60c843438619003e2c540bb818d19762b8c55d82b51d8e1dac35e80de82ef008c08c84e906421a1c30c801f000e031c58a89c502ee2b8c8758cbb0dda086c55d41779dfa046600380c716421a9c57181950045031e011817717ca008c0c5802302ee13a419086870c321a9400380c71dfa2a844d6832f0231031e3528023000e007c06341778d4a008c00381951011031e0ca8ada8047001c01180c709a21a944b740c78046001c00f86a50d4e2c544b78b21018e071455d40c789160ad4661810d0dc61b842ae87670e6227140638a5301bf00ac54580df142d031e2c586191d8d008e2658023000e031c0c881c5101105560bb86de818f031c01180070322202455081550dc61d9c76386190b1609c44fc415589da2552063c023000e007c0c88ada8047132c01181c50046001c29388088047001c01189ad138a1a8477e89c28047008c00380c702aa3bf44aa4155800e008c06381551dfa2b8a0aac2f70dda1b843ed8db90b5d031e40480c712de1a844b640c7825a122c0638b211576330c086859b0dbe1ee45458fc70566291c62e8a1701860b7436840c7865e1a848958ab88047007c0038b1515b61a8477e8b12800f008c003801f0dd61a941a1850d0d62141424580c709d232ec56582b5022215740c58644818f122c27783430a1a141435289810f5219140638acb19761dfc2188c6b01b61b7c36b87b70eda0dcc4208288818f0d0c3d486450916330c37186db01b60a4a003cba3000d014615a82fb068d001e0aa818b02aa001c01186a5099a007c16a848b00a2031c38081c5059e086406d823a843324ec4a1895100561cc438687650862044422383e307ca086211dc5350dc61b8436d873104760a4e10581250f1d08ee51e802b14e1014600f8023000e0b5424584ef0d4a133428a87850f1a1b8435e80510e020714266853512a20a4c11d893a80a3007c011800705aa13bc02842d58d4a25dc3808a9106a61f6c52c880304a216a4439877f059d055600383b502a90b3e15a827113e9055600f800700461a9426680c702aa0b3c875891913320b5438089a085ab0c9440182510b5220a43bf89a8859f0d0c26686ed0dc20b3c2ef870112850b3e0e28fc70e5e1bb437085351276254411dc2b5005505560e282711439031e3ed800680a31a9442340079746001a015c2fd064a18b2003c023003e014435286a7165a001c0c589d4800f14341a186a70d4a133419390eb077e3f1c210872f161e001c32482fd00560d1c12886090be62a72015c2b3056a4234566808901c6182c5b485da800f1a9435390eb0dde1ae436d86f10e2604b4245890b0c12182c25987d70bba17ac2f984690afa2a7430680070e921de431a4007a0d21aac00380c700560d1411d40518046007c028873707c1014635386a5068613342868b2d0546122c1f080510c9221d436f86e30eda1b6c3b3850901b605541058acd04ee10c40878449191e1f5a13bc2c52119082e15a858e82ab049436a40518d4a0d0c151848b09de1a9c266820b086231ac41d810f0dc61b841af87670f0a112428a861904fe036c09482d518d61b8c38f810f05fe2b3408e82b504ee2ed434880510df1008e011818b0149008e1678155014a008c00f895b15ce290427788750dbe1db406d830b0f4615e4317812518310b3e1678155014a008c00f895b15ce0c2c1a083508617122c2778159099a2bd43378431021e14ac3c2851505a309fc0b483e507ba1492167c0a502aa008c127c50d048b307428241778eda30620aac1910149042619f8a7a814b1bac05240ad866a1ada052c023015a02940ca8af4814b007c01180a5015a042445e861909d213340ca864505ee32ec376821b154d046608885f88213065435840ad803e008c052848f220213340568155021204644e9898114c621d436f86e31f8e1d9c41a82d104890466266866f02ee245413f811882ef056c17b86ed0eca19bc266852b08621c9c1278105022211744a64109899a042428a87850dc23bf423e4109899a0424096832f0d5d05563588153862a09bc50c40ad804602b42a78644815b007c01181530a9e2bd4056895a82a7153c3584109899a245429590d6814b14342828195003e015c88081090e2a14342828527025a122c26681530842208407380a50bda0152052c0a51596166c54d4153899a14543578785065e1b8429a8980821314342a7850481cf2604350897e814b124c350859b1591015e2268b2a8057054c0aa802b0212015c1a69068805f04540bb40239746008c0c58023005e007c0ca80a517ca19245f282650c6e04b40ad848b0632440426682bd0862) (ReplayFast.packedGroup 6 0x3b341448eca84070cd449f41a78b0e30f20d1c247031a123c1238bfd0492099c13e81a306aa1f7c08285f10c6e045c0d386a70d4a0c9c2098202834f099c13e824903461f7c08285f117fa18dc08b84f302b60994265843107de0cbc0d3843b0ede1eac15e82050eca0f2c33084470a7a0d747b0420397fa17c459641a78632057415e8117040a0cdc0d38aeb040604b408a87d703c618bc12a443b8a262bda123c24704ce09f4210833f0ff910860ca835584ce09f412481a31da1069e12e81a700020a42151c2a30d4a17d2102c4b70c52188425e820506aa114c706441f87323e6a0ddc083037509ce01f827287c3057c64b431783fa0c5c3ce427d8a4e09f405281e9042a14340cd83e1065606343ef81050827132c1f7c8350dde1b6c37687650e8618bc07d90df056634121f0c18d17fa101431b4341811207e213ec27d05c71bac3fe427d842a1b1213bc9c70d422722052c527014909a62878974814b09a4003821507c209a413b80a504fa1a9c589427d85c61a9458a40a5814a2b6a13bc01f04d30f84134851304ee1a9c352826b165909de2898ae909fe09ae2f7871b0c8618f420f426987de0f840f48bfd0a1a106c62582690d4a433428082a305fe104c0618baf2106152c13b8b8708da1fc2134c41b17fa433413585f50682312c13480c3175e17ac13e426997fa09a4209c32b09e6104a20fc3550c01106e20f826b09ce200405c881087df0f8410a8bfd07de26bc35389c687df2ff4866863687c30f8457386a7048e2ca21f0c01f0516093a1eec9b10d4e27421edc4cf0a0d0efe05d822284eb140485e41e984ea07a41ed8a6f0d420efa1edc3db04ea07a486a8a6c87b707a41a18275042a029453440c7a1aa031a0f4c27514ce1a943538a6d14e229bc0f4818c84eb149c13a80230a260b6441f4275880a29e41238274877f29b46398a70842b064410a434d800e2ada10ac249042a2a9c1df834d02ed0efe0c88249042a2a9c0c88249042a008c18e880a876b2b2c3508ac88753435401141f183e21fec785436793ea1a844f9435192a21a844a7433d94761a8451e42818932194a124c6eb049105560aa8c66849f1ff4272833c8493092401181910ffa0a041274215983a08521a6c50b01b632ca1a3c35b1599085601182150d4a1a9c565831d15990d0605d85cd20ae1ce219eccbb0ff90b6635286a71539093e06d8c7b0bca185c28490830672097415e8209216a04c409a80af0cc214f45d38440842b0b64127831b042a05da127c7370686093a19ac251126d0b6612483430ffa05dc28680db18f6185c161c22507f90a0606d8c7b0bd6312c13ec3550c1509d63538a988493144c0114247997613940bb422789ba20a2112c2c10c1614f4330409789ce025a0eec3270b55058e0da8162839b3a6c32f41cb85b636fa0dac1b5100a08620dac3a1075a0ebc6bd41799b2240e41cd8d8282c735e46c740b780ea04ea053c13d1d0101162b090d90bb5006e02285d3008a006c5fc8a1f0036011431382c5094228240da825f016e02cc08d40a38b060d2200dc0450036058c18985cb0c05006e0538179008a028c00d40a782f2011405b852d03fa029c0248225039a011411284e914921c640ee81c581ba16541254179808a1f6c576817904922b0c4e582fb056a0ce44bc8209045204941858b2282f307140bc822703362b74197868d008a02dc274852d020a425c45e87190b7e186432584d30bf22b9413e8ad309220d7c22587631f8e1f7467080c3024a072c3b48c550cba441a113c1c502f2066c02280b70a5a0414274832f09f20c7c58b8ac3056a22f438c82750c32192c26985f91646089c0928569092209f45824227870a14045a284810ed22c1433b865d044e12fa0e2c6eb166102f67868348808b01140e280bc842717cc10941e989ca1724341861f17960b642e783ef0a7e1a641a440bd9dfa02f20ecc4e50b92173c3038682817b011438080bd048e27f205ec24713ba0a0412382c305fa011416b81e9063a02f40ec431d8b92182a0f4ca6b129600ac0f4873083b3014401581d8817b1cc437080bc85fb09444f342c3856a27c2140c3b50089091e13880448413036c10441198b5242aa022c247008a04645764247808a0c4c576411985860cc412e8315020e1cb205eca1110ea249204bc0bd0aad011608c8097162e139406c8693012e2c5c2728cbb0232011450f81db1c29046604b8b1709ca04644e58281023230744e5411995260bf404b8b17048e2cc4549832509ca19c41e6831d0e5e3f1c3ee82f701860464591431d80a232ec5614247812e17dc58b40d981b220f4284833d079a106c09a8131210602bc78380e11ffe0d9c12342818672036c2848209079a106c09a8131210602bc144913683b30ca454b416f89f234aa08cc5010fb214045d7908305120e1c0579136817b02e41e680bd0805025e52d809712f20f640b7867103b22b0c18d811883b321d437087310dc61b6c15a802b143e2a4c16085ed03b203645828b231a3e1234092820a82df296c4bc88750dbe3f1c4e58327106a2c8c1458b3102de3384092864d0d96287a04bc0970493062c4e5409787b2425c7df80650876168404b8a93066e2e5c124409789d232ec56183d9022222f430c832709a617e459182b5212e187c03287550b523efc1408b3109f2)) (q (ReplayFast.packedGroup 6 0xec40a94163832626ca0a9cf7520d63782097c4e10e31047e0358388820b102c23340fb800e27f2073c163036a039c10c83a51efd039e1d8907881bf001c4c340d9890e2b5a063c6410fc9029627e84c6812f1a8c4e940738c2610e202bc61904f901561a782ac80470b040e1401f80ce04ea00cc0ef0009001e00386eb0046015c02a82c7003e068c03983b5062a174c2728689018e008c0038055003e015c0d186eb00e60ed400c85d3012d01ce00380550346008c00f82c700e60c542e984e50d120294063c1f90f3615547ff40a58046001c02a801f00e600642e981a3012f0c5434482c703e216342c3877080e7001c02a819503220b1c02b80230dd61c5407384f319861b7c7e3864d066209bc11b82db09e20aac1958c0e80ab001c77e80570dd6015202bc0230dd6001c00f819521aa068c6f88057058e182c0c880e303e218242d485c50b720d64333866109061864265807306a20cf4184810f1b721b7c37186e91f8e1d9c3e584490d020cc40ed87ef09462b344d381e9024a0cb40bf4073800e068c011801f032a015c071860b0b8a0b1c6f881f10c1204742dc86610c320d6421986750cce16a401385dd03a20a040c890d50dd60cc477d81db0fde0be4092846b08de0ddc84180c301de09040d680731986043436f86e30fe61c4438f881304f60b4c166823e80e7132c12384f302fa1bb43e1886b0a6e259a02bc0070046007c198864d057e3bec16d82a905561c041e68073084a069a011c6eb000e031c011815300ad008e37580070752001c37580c70046065413483db034637c406c8cc3060a029437487cb057e025c30581f107e2076c5474097818e1bac04b40d995821a8455f40a58dd6031c0038023032a09a466186df1f8e02948808277065605fc0928331057e3bec16d81e5055502960c88006812f28743508a1a800f029407d80df000e068c0974007800e03643388105023e0c8404b411f81f6029406f82b501b204142e983830d4a001c0c68cc30dbe1b847e3873100562a6c36386510c89041606f802281f7029407d80df023d03ee00380d90ce2029413380df004613941e682650a021f640578fff06ba402c2658111091e14b44ad8cc30dc61d9c22584470c3210bc82e868681bf001c06c85f7003d001e06380a50d62036400385f71621036617180a5814a03640ec80fa81b3029406c80c701be007c06e87e0814b02943af8104814b031c0528105003e05741ad80b909ce05b411283cd0a02113c7ff416d81b2041400f835b0a1a0ff2082c0c701f6036418e80de81f7036401140df89fe130a06cc2d7219a031c00380d90d4e037a06cc00701b1037e1358b1281b309ac56d40c7820a03640c883330d6e05dc06380fb02da25341a683b50ba6037a0b6c0fb018e03640c881770996073c77e8715225605b4197861b1669073e77e80e6823f047c01140d981f6031c0bb818d0346073c66186df1f8e1ff401184e5020a077487580d90c89077607d80c7034605dc0c681cf19861b7c7e387fd004613940828af505ee03644d841cf825e2a9a0c6c9810d4a256a0bbc33f020b1bac1248105018e03ec0bb8215129a153c06fcacb134a037c51c4177820a063418a80c701f609bc493848b02ee13947e78020831b1bac12480c7076a031c07d86eb01ce134427881050b36064438a4119865604b41f641058492041406380fb02321a940c684d1039e008c54d812f0ba60c942818382839f17dc0bb418d849226044a682fb02ee0ad42e9820303ba307448a41198492041406380fb09de2a9c4ad8a79091605dc661815909a20c142cd85d30dbe1b9437186e913622904387876703f6307457a866f065a1c94272830502b20434218827d088e12a430c826d06ba0f2c341811907fd05b62428020824f0b6c7644105818e03ec286810509a209240b68a99024e2b220b6c4d10a1a1a9c53c8aa7024f166c12283dc820b256c353897e818f04142108105018e049c6f88176824f1c0408284510a1a063419882bf02ee049c112860b0c12344c2b0836d0fde1164085849d039e0d02093c18d024e03ec40e816d09a20d9c895859b13d5091e48c86a1122d079629e860a831b0644082416d92561a844944105820a0c740bb4105824e03ec15181a30a1a05dc6f8830718ce1b8c3b3827d0c320b0a07dc195031a05b445e8619064203ec0f280230316155c3228105048e132c2fc41e585e605b20c6c16d06b606320b6c1e5032a122c07d824909de062c1ee812d02da2b240888af30f162b220b6c4cf0d4e29e455381110c3605b20f2c12701f609240c681951be219240f28317211e0b6415a825103ba062c31b41e5824e03ec12481951016132c088818b0c6e091c1f7412784d6063207dc33f032a0a2409380fb0669049e0118195023e0d6c09386a103462aaa093c1a31551047e1278aa681f7099c01180b903160654228832106b6174c45e90970a5a19141c186190c4a16f408281270606047c83b83370882079415682b10566096413c80fa8513008c05c818b032a068c18b82b505120cd638087fc862f1a9c3528347025d0a26011848b09de0d6c2968645020a1d1a13ec4d718c506d624181b4848f0c9c123427581660c5a132c0d704e905be279816e8493099c13e40a584ce0292003c3d9000d05d60ba8002848f0cbc1958a7c840b) (ReplayFast.packedGroup 6 0x136c220816b0cc21b8c1598ca6867b126c2418fc103260ae426d816b0dc61b6c4c28e3d1c8638e469a815086773c1c03591130a890b8e24d82770a92391c81980d10b86152c0778ecb06c90b2e1658e79071a39ba165c39705950b4e13b8e470b8616dc01142cb874639a215ccacf155a26dc0b28af884ef187c312854a84e3391c00d421592ca09dc4b382151f823c3c138891e85031aa476f427784ee254c0cc821484ef0dec38b82148453189472341d98e0202b20daccef1fc2191a0bec4db0eca1b84633810f091210c416584290e4d0466114827c815b006c0568c1d03221412056c0ad003604641718504823309dc05682d301fa0a2c14084f706760f640ca81d9023206d2056c01b06a202b4169817d0322065413b81b509760bdc67082b905010cee00d8350834f08a439b828909ea069a0bcc179067a0cec1ad8d8487b306641d4c70107510ed6270801a8753149c17140a589be0f34052439d821e04444a243838d4625fa1bdc6a312d10d9e1b490330c7d0d86337866d02d9089635181ac8433089410c86a305990b5616e82d483630aec0d8435b867a0e5c6cc433d82f20cec1d683951b0d0cee1d883af083d05e60bc903907660e747c9421b8676086a0e3c10b2149034619e86bf038e03421acc46d076e1d2a1aacd431a8e0e8c6a543518dd614121a6c4672031025e04b89d0867b1afc19e83a5071a361a19ecd7b07323db2100c31f0b7e08020e1c1c3067a066456f4347892e0dea19ec33d03860d1c4e0834d0386125c3d48b10867b0d4458f81c309fa210c19e43518e2e070a1a6c19712d50d1e0c981c2867b1a8c58e432ba1d61bbc35c86db0dda1d9409684f70862122460c84d3088e117c0a8863306be0d848234323822203f2169c01b05a50bf61628666848f40cc3f64237803609220b2c4890699041e52a82fd132a041c11b8197048d041e1238165020e03f47e08a6105e60cbc1958a63067e28ba17ec193048d041e11b830505fa120c24b8a55025a008426b91470c3644ac15a89df14c20c8c0838a4085fb08dc67786df1f8e0bf452a82f706790bf667786df09f60bf47e38ce1067b1c5c5314237846e0cf40c98910867b24dc1a3833d125e08dc1ba84e112721a8c145893a868f0cf44978327046e24cc3a184890c5e1c6c49d83471f8224b41a6c2b5022215721a3c6a31271011630b8044867b066411b43358a5e175a199c4df1d250c865318435163d0c7649b8ec312d50c5e5c58c0085df0bbc000828e862b3ec46f783e51f150c4e208860886070b6c61d42fb86be06b2132c0b909ce3ffa046c68f0aee099431a85290a421ebc04642658aee1ecc3bc87a50f2e023428f859081fb099407e819313490bce27b812d0bd103f607e894d05e62a9c19382fb157a1e9c41a42fb84ca125c13282f3154e03f44a68c6b0dbe3f1c8758abd09f60bec5658ce105fb0494326879885f70bcc55380fd129a31ac36f8fc721d60a2c55e42f383320992003c00705f9006e003801a85c7001c18942d9800e3f9a16bc00715290b4e0038b2e85a3001c58c42cd800e25ea161c00708550ac60038afc8547001c4b84289800e2b92140c007164509f60038b2484f7001c5934279800e26e213bc007139509be0038aee84db001c56e426b800e2b4a134c007154909960038ac284af001c562424f800e2b1a124c00714b9091e0038a5a848b001c4f84241800e277211fc007144108de0038934844b001c4ac4219800e25f210ac00712c5080e003894a83d3001c51141dd800e108a0ecc0071525073e0038a768387001c58b41b5800e25e20d7c007139906b60038b06834f001c57841a3800e273a0bec007166105de0038b1a82db001c5994163800e2a5a0adc00714bd054e0038b088277001c5574109800e29fa07ec007032e2b0a06cce6b1cfe0e4473b409d961644f456a4049800e2bbc024809d092e2ba204ec00715de058c003812d09ee0124241817715ae2bbc0cb895d013a1bb437787650db61ae406c843109ae043c223839302a10366241843108bd027617b8fe50211012607e804915d205dc06c809c81fb001c0248ae915de064c09689b2813b001c0b6895d15de13f40248ae9032626cc087809d01fa431c0a98c07079a056c57040fd800e0124577819302ee05b44ae810f013a26cc27e8ae9027630ac6168e41185e056c57084df079a100c26380fd015d04ee003810f13662bbc27e8ae920ee04ec6048c05180e04040ad841d15c1054e86380d71c8201d420b409d9d7205f473e4049800e2bbc27d817715ae065c4ae81530922043c0d181a715c20d7c6eb8e6d0142027408e8a43009240ac850847908f6162432780eb08d22bca024c26702ee2b5c570835f0922012477781af0df6414c12b8f34834f001c0d18aef02a640020d1c17715ae054c07880e682a7001c57784fb02ee2b5c24881530a35063634e804b0d09056e08784d7091210c427b815b05a105f6863907682ef2bcc0038aef09fa05dc257907f14f612b40b6895d0a32064c4d9832b021e05f4574882b06fe1e0461f909301861f5409285dd0c5e05ec57b86f309f2322a0bec00715de13243a185f90c5e18643694177800e2064577416d800e065c577410982122bda0a9c00715de137c82a835d09c62574570838b06d641ac81980410446290c0508de71a72)))) (q (q (q (ReplayFast.packedGroup 6 0x1824071836d0f6211942ed908306ee03bc04143499c5609fc710433f9baa378c13f8de080ef07dc0fc87bb00ed0cee373833a867b0b4c27d837720650b8e3c882e286771eec15643258e7e017a18fc73503ad02e605c8ae6862712541bf8e44814719a433380a30c110c161c480d0860716cc33342fd8c12126c331860b0b3a028c33342f98b0a43820d1c27b03463f940b142ef8f9a1c446878724858f22fc16340a38c22028a172c233042a3dea171c38b0b2507761c581dc85870e2c16142cb87160d8a163c38b20d10ac61c5859680570eac015427f874e00aa13cc3a5005509de1d1802a80f701ec0154275875e00aa123c39f005509061cd802a84770e640154233872e00aa112c3950055087e1c9802a842b0e44015420b871e00aa102c38d005508061d9802a83fb0ec401541db875a00aa0bfc25d02fd07568358246836f0b1c1a040d9847603620a2c2e105dd04be7e0801a820b012c88140db89a609fa05cc68b165102461d0802a800f001c12040778d520342026c491005500a6026856b06e2000402686c30d52036c2b5847f01e600a41db8077017202ec05783fb07f21e6c0978091093e041425a81010f1e07f2082c40d21dd00a60ed802881b7075411980010ad6013436186a920aa04140db83b70b1a01dc2078ed901aa036c0128437028a0d243cd85a1093e18540fec51b0335075682a81b701da44da0dbc4df07ee10440e04105a0aa000402686c3036e04042088105014a0fdc0e0c605015906de02680770949052e238847306ed051621b84110b8104be30289e1015904160808ed881070c4c068407f810601fc01240e7801e005c04540d98b0205040a28d40816717fc05981410296354a059ce7d1c7e05146a3407381ce0f240154011876a006c18f84fd025e00440db80830a360d3c0fc40118ba6006c1da831f002220641b34011825e02cc06c80f300e60acc2e9801b001a00240cb83b501a204140e08205060608041c08010820b047402e8819044d036603982b3063e04bc0fe801b0166064c00684fd007e087c18182e51e560d1c4218657021607541564073863e006c27e83b50a360d3c00d831f025e02cc039803f043e0ed4020803d010a13f428d81fd1e1e20bc01580d90dce10940544073863e0ed4343801b09fa146c09780b3001a002400785d30ce203cc1058073044a00ac1b384be80e73b6408280728417006c27e83b50a360c7c1a74205863e19c41b3802b001a003c06880e71db2041480c41fd816609d47ee81fd1a0222e2097c01b09fa0ed428d812f0936006a097c01b09fa0ed428d83b5063e006c10a82771fe61744343802b2242082c27e81971e1e19c40978a491f82190c32b856d023a081426380d908121634125832304f201b474186551d0909e613c82b11bf636cc3de8e5085630e8c739808d1ce909e672e83a31cad036619180d8840b08142ca8ecc84ef006c077820b09fa065c7878fc11086126c08e8323044d09ae4d8812d15cd08ee09f81470286352210ecfcb00bd08561da831f1fe6085410e820b01e2006c18f83b50d0e13f428d81971f82197424d81f900ba089e165802a844b208c00d421584ee006a105c5d3041617441b8420b863e006c2e990f30bf90766006800f0fa507362b1903e83730eec0dc8dbd041e377a0dcc20d04223be20d6c19303b105fe15e8ede82f303ec35181e882a740b41b7413b878e05e40154109882a440a068c3c301a200aa04ec1b9005500be1af802a805b0c64017402b805602740168ad90e2e09aa016c09d005604244d5826b005a04ec56b8fc10fc61b7c7e38ce1024a0bdc568864d092e1e7a09dc09d005604244d5832f09f209ac016821502762b4432684970f3e04942f4413b805a0bcc10a4109805602740c9826a813b066404e8527027600b410a801b035a33cc36f8fc707520644145810904f23f94158409d8a4e04ec0168215003606b467986df1f8e13740a98331057e06441d48efb04f2267416d912b19c23374158402d832e00ac0ca826a805708ec0e6817f013a00b40158a85161a114424b83250396065c5878215044e2ad4507913f05f90736112817f013a00b4105823b00562a14587849704a20c040cb8a4b09aa0854635860b0dd216a42d987cb039908ee38b802c841700b404e820a844b027401681cb04171c5c586417f867e0274586802d005613ec11d8374813b02740e5802d041613e4016822509f60ca424b851b032e08547e98c670dbe3f1c0bf81250d9908960168197042a3f4c11286a316020d2c17b4225805a082e0c986a313790276346802d068602741a38fc103262bfc5588165137500b60168153015a0a2c60e8405056209e40b2813a805b006c112402b805608540cb815280572c0c0a982e3161e13847e08ab5060a122463380210dc61b8430c86db0e6200b4795868715b2292c16d82b5041600ac0928a850dba283a171c15305c6066456c42e39606054c3f5832705e50b4e256913a84530da4819822885970d541658e6b076239ba165c3ab074a39fa13bcfc12285072e13b860881b30b2c06c40558396015215cc42700350a6e0c9801a84ef09dc00d40678216019c160808a84ef1384885849b09060d1c7878fc109c209dc2a488bd1c8e00b4343811d0b8616dc17c82d321520cec17182150536064c19e82b9024a) (ReplayFast.packedGroup 6 0x6540c480151c26049400e80210036014408680df03d20cbc0b7912d047d014600e8244802b0cc477d82bf00a2192c0ca854f0f8a079c61a8015001a03cc0f280c080a30b6c093851105510096011801d06623bec15f864d05b6049c15481390f89008e1ec85f1000f001c0bc801d803a0d0c5d18022803b182c2d4801d004a015c02882c10c16153c0f8860901920db41a086610cd2193424e4057804a0074160860b0b52008400d853300a20cc42a782ab0fde02540858f0b036d01460c4801b009206d4134402580c6009400e8021061e066a012c25d05820094304401d803a097416083190c12018c012c54b0c2e320a00ec1950c1616a4134801b009200743e78288803b0654134801b00920b0430585a90c9a198404386670c32120c08886470f8e1d9c225835d04ca0072011c0070d4607a4010800700a2058c056860b058216a430480230346193404386670cc2120c30c8617004a093c08886470f8e1b6c3b38157089601e41ae81a8804718242ee860b0b520b04003830101b61bb4378870d0f861c4c011815b04a207ec10b87210471014618880ac8047001c30582dd1be216a42dd8177034a008a003c01b009205b406d800704ae02b4091809d00a2015c188823e80a30ad4010801b035e014439787331f8e060436d87dd0186006c088804d02ae01e4079823f02e20b0472a40578c9a0ad400d823f00ae37c416082dd1036198433383690126186424181a9022201e422586d902ad027600d800704ae012401081af02ca09f2003c0ad0036012406d816d00c60b5400380ab01ba0622031c2bd0c821884330400780360b5c15e8021009206bc27c823700ae07ec0558189000e09f410c812d0de21bbc21884890e861c4c35c845f0c5e1a3c319823900c62e1c24e809c810f193404340ab804202aa091c021033504661f183e71bb5036e01082d881a710c4244883a815f000c0ed80911de1028e01784db021e013443886e50dc61d5c3b384a6813b038c0514095893a0f7a049c2fb05a1018e03182c680df01bc048827f1e8101be79981db1e6d015e124825105ad009615a824e804302b40c8818b004a015c010826903121bfc0da4021804a062c0c4805717461a8c0bc824f05820ad430d8cf90042096460b827a804b0af40d680250a8604d40c180931746015c33c8191004a06b4037833904aa18bc2a1812503160624186908d034e05541444093884a1f1420c406f867201ba012c33904120aec12e81df0316015c33c833902be04dc09881bb01a6009408d8145030e025424e825b08ae0a94057809309d60f843304095857606ec08d8bdf004a025407880af06e201ca04acbdf03620aec0dd825d08ae42d4881809d012a0f441bc81230a7a07ac806409589d602541eb84410bb6199480682cf038102560a287b503fe025202bc29b032209bc0ac818b031231ac371876701b61dcc094805704f9036e14d8159031606245d1816d032209bc635836104ae047415a823f1be20b041688119021e13d424480db1cc1056611b819103160624184829b09ae05640d682d703f62e8c0b6832d06c20ce4137825118d620a440386df04ae0acc3b9827d09ea19ac177402183261224010818b0311054624484d7021e10c427a8159025a0cbc17b912b0e8617e437686ef0c621b843b286db0d7205a4223815108be05f42ad8035043e0b2c359861c854f0cbc17942a3845e447214cc5991fed0a467c282991f5909ce13982911f3a08147d6429184ee08547ca42739f0a3dbc1198f7884230fac1088035223103562bf8324814f029c06a420783fa081a136c1fd1f69081e743813d1d7d078e5f98c0a839f39446fd8db30af63a320decd4b046635120d4c1bd035209e413b8d72837b3d4c6b7802b1ebd06a66b581fd1ead053e75d82791d5d04ce09684f7061205546dc862f0dbe101c7e38816822f09dc0158d94822b3eb413c8da0820709dc0158d9281f70edc1b540d7821e253a06acfa71f2a445c75e40bd85260c8a058cde71f6a0f9c7d240a99b1e168c6cd402d895612b424b8fa2803b00bc1364013a1260a843c040078632097415e8c4b022e00b4003829119ca007405481eb03520e1c21280bd0025001e0568c4b0c52185c87883d301aa001c08a87f4800f312c05686290c2e0f4c06a802d022e0af405881950632097406b8387022a00943848c27179e00fc13984250822441c237814f000e073c0268f1481af0c6412e82bd005a0a0432680fb0272035c1e240fb857a0c6408a80250e1200fc068402d8c9a140401640b181f6040a016c37f168a126409c8133054e11dc05880d5095a00b2081c64d0566198205ec0b1037a02f41038fbc81f702b40ca8629022e312c159831904ba185c87883d301aa04543fa8709004a309c5e7803f02061094883846f029e001c07d41038206312c159841b0a02006c0d486170c523f0c2ed835683530c6412e82810522339400e80a903d60342054c64d220e02a409c877501623ef2081c41b06fe0acc3268499103d037612e833701ba0c4410985f32222078c36b8ecd022a00b405881030351086616b8fe504f906260568ba3031202b40e5821884073d7c7a982151eb1062605683310d6e080c15f82ab0546072c0c482cc85573bec17082df05b6153c0e583310ace1934280860b05560aa47e486670cc2)) (q (ReplayFast.packedGroup 6 0x3de2020c277046639c40208e7a80e309dc1198eb11d6e010602080fa80df01bc11982771cd101be73c82051cdd01a60de8d4680230ef4008404d809a01a40e0827704663dca034c0590126093202cc04d010e36340fe8f98809b3e840268da504763ec2026c04d1f4201647c58205038101660208f4e809b01347db8fb1013e02b4078860b1bde0f9c89b81c280a7077c7a04045848e08cc6a34033837205d40508205046608ec69d824d1bb1002603481ec8003002400080118082093407881568013000400480f3002204da004c04d027600246b380ed000210446ce80450f7600ca022c0df000203b40048045024e2d8c5b081c3030202a2022c193000100ce6b086a9046207ea004c033001204ec03c800100a6011409d80090822000406f81272081014e000819300b20002004c13b00f2000401981fd00a6002402cd0e1021614bc881400988e203b403880090002344476c80a50d3602c40e14053806603b4000815b040d01160388389040e14bc082403380f603b409d841100023cfc6f08fa900663c840298fa70ac6011408280b2808b03b4038800900f200047d38cfb06ba178c7a7814b021500ce0ad80b31cfa0a740a48f5c802302ac8354001800201cc00880330122076c0778e2480670044039800101de0d22008c07300020bd4039800101de38cc13b8e2280030044026807300b2063411780f1032e00040da80b500663dfa000c059009a0634039818900d604d40b78011008a000477181a3068a2efc7bf80a503150166008804d00e6074406180f10131008e2bf87bc8023004401180590122076c78e40599e3209fc791402380e601640ed809100de39bc011814d053a3d5a037c03d0fd23d5c0a38eaf00c640aa02cc07300c601bc02c87e90336051c01e807d04fe40ac75d407d807a40ac756406f829a05040cd829d1d5a09fc75d40599cd609fc73f401183120044790807303d61eec7d280591d7211d47d5857101e2000c79f8fa51eea157c0e4833e80b3000c7ba855f0072067402c80f100fa0cfc81b808f0dee1bf434b911b02e50046008827700e63c9c0c681eb1e1200cc0788de68067157c10680328023062478d80730f763cd402281eb1dde3dfc03780f1002a375c0e180b501d608d40088f83051614c2037cf351efe07ac777822b016a06fa022c073031203c4077806b041203240af860b0c123c1c2f980450efa3b8c0d680af00de033419f81af04fe11547158f230dee07fe02d808f054506be7bb8f191c4208bc05a40cd8122076c7128f1d1bb2016c047822f041a07fc06641ad8132065c0da818d041a06b40da82770abe06ba0c6c18d04ee3cd20dac1b51e1101163348303008906b60d68f7e841301cc078801481cf3d346f68f871c6a3ca41088fba8197039c06541ff850a094a0fdcd391ab602d46cc41f9965227442ae804883ef01c40628ed883e3092c0368a811e65041e06e810683b307640f88277040a3e7a0f8cf7104663e220f4cf331e6e08cc79841b7836e39fa0f3c2331d5d07966a98d4f04ee355208bcda3022e35fa0efcf39042a3cca0eccfaf05ca3e5a0e0cf991f6208547be41bb9e3e085478c41b79cee085473541b584ee3bba0d6c1ad1e3506be7bf8f091c6600ce1f28032835b09dc2ba87bd1c45026619f8fa51e7e38a404c8f20834f3e9479f8e291fee3c820cbcdd704ee379a008c06b01de01941c48197002217642a08824832f17542da859e8313065c0c441a581de05520ccc079038d05de0778176832f06640ed81968333066411280911ed906660cc8f768337066c7a941a39eaa09dc7b1419b9ebe09fc7ae419984163e4a0cbc189048209fc7b4419583ba405c4eb419381be049c149402983ee00a40fc419180220c6c666418d80de3d220c5c02f038506260c48f751ed608cc7bf418983123e4410a8fa48313081413b8f9a826715941e040078266001a0c3c333000d00b6016800683030cf4003417d85fa001a0bcc313000d05de722800682e30764003416f85a6001a0b6d05b000d0296052800682d308a40034163868e001a0afc843000d056e0c6800682b3198c00341578d0a001a0aac7bf000d04e63698006826f442c00341358802001a098c9e1000d04a659c8006824f3a5c003412393b6001a086c9d9000d037e27d800681bb125c00340db892a001a064c4fd000d030628d8006815b146400340ab89be001a032c0650022169204ec517000d025e0cc80068127001c26f80930f7e11fc07888588127024c03880ef012e025604a809d1b2e09dc6d2409d805609e47d84097800e0f3426f8097013a02b46938fb11a5209d40558fb6815b001c1e684df040207f46858fab1a1a02ae23390fa813b001c04b8d971b4a076c6cf849721f5025e00383cd09be003c04b8d971b4a2dd45bb81db014a0d346cf4097800e0f3426f80971a4e3ec469480a504ea0d347db4097800e0f3426f820103fa342c7d58d0d069a029204acf8b1b0207f47be409381263e847cc81fd01de3632049c09301de021a049cfb1047603bc6d240878466091c6cb40798326001a031c197000d015e24d800680a33abc7c5845b1ed900967568eb3042a3aea011ce6f1d5e05047bf4021812e26c200ec00709360c1200dc819000d00568008007815a00545d18006802b31cc30480250046007419882bf0a4e) (ReplayFast.packedGroup 6 0x5608f80150b49005e00385a900ae0374008801f1e9e025c013809d005e001432d80b1007a19cc80a8f070822102400b80f3098e10e42a380bb1b4d00be0028057058203aa00fc05701ba003c006901907123c1c2978539066a169409880bf01563ffc07481f68023001c008805701a23d3c03c8057000a034402580450d52197432d80dd0216007415f8323007a408c121401d815e040a008c007039a025c03c8057000a037403380250dd600f2003c01d00220014003801d0cba015c06e81d904e601e433d806713a22ca40968024803b001c068801d01da043200ec05701a21aa403d906b00c60754083831d0066070a003c00500ae0374003806b023e00540788ee30c86088c08381c302ea025c03180790172019c0a581510b5a01c4760400780ae03743dd801d000e015c03d80050cba0acc06e8483003e07f40178116803f015c03d80050cba03740c381c3012e018c1f18f890cf62ca402480d312fd007602b807b000a197415980dd090600740c3801f0082062c7bb404180563dec017c67b012e018c03c81f9021e25fa00fc18b1aed007602b80dd0f76001e354880f01ba025c0318079077e07cc08389891432249c0038740800b015c06e80a7000a01dc03a80b101a21eec0d4813f0286053403190c70e960ab200ac06b1e0e03bc098400581e2029c00a800500c60072002c05701ba00143dd802f05590076017801f000a029c02b80dd055e162400e81a9218e050c09f814c807b054405c402f800a015c06e82f9015a00bc17490e7030602ca017c057000a03243d8872b01ba0be40218ed9098e0f2c1ea803d0c12015c002852301ba0be480a87b1222e1eec053852f0ada07140368a9b151a070c218802f09a619bc27a81f11c42331c78c87bd035500f601e8057000a03ac06e82f9222e1eec053807f0c12019402981c301f203c40e7827702420102029c057000a03ac06e82f90c12445c03281c30a4640542b687bb014e025c03180f100f20c8c0d0812f020e014c08c809e80a7070c029829101ce1a3c190405384ee02e4046814b0b5a3e3201ec05701d6037403b401f814e015c0588057000a037419d4005803e029c04b805701ba120c04c8025027e01bc054812f000a00f403180790092014c4ab8adb0dd6028c37f80b880a704b448989ad08621354438802f02cd00f602b80a7007a0262002c0a700ae0264002803d868a014a002c057014e014c0538057003e00940688099027e01bc01e80ef02da0f5420c80a9025e099c04b80dd00c601e407890c704d6022c31d86170c162824837854d0aca001415b87231fda06cc5de803901350096012814702923aaa05ec12f117a047200fc0a701a2037403c80ad013a029c02b8199003e264c0318161020202f4097814517be06c4263806f192609cc305810f063902f6053809700ae018c04c806f00a60d141ce40a780ae0314053824d20961a7405e8044820704146a840af815e3ad40fe8eb2814f03140d280a68153018c08e40a78152040c0628057014e10b40ad4103818a055408840a9818a015c056809d029e1aa406e80a902260a540538b87020642c4310810b030a03ac1e781e1201902a60ab8057029e012c83290a104be02a4140415780ae1aa418c817e82ab060c0aa4151825a00820a7c0570d520bb416f8761051e1d8417882df00ae1aa401385a90442182c191810717d2083c5f740c5818a053c02b8151029e037402b880f01560e24783853b0a5e04c40c788c91db21b0433040c581ba015c40781571e0e0314098415780ae053c0a8cfcd0cc1053e06e8057101e1eec2918359001a3d3c6ac82e7008d05361168d4304ee352a0a3c277040a3ad2088c0dd00ae051a06bc11101ad052e4bf8b3502a227420a4c1e70049037e06f80db0181029e0538044828f1aa407581f502160a948588660814f029c116813d029208ec752411588b604166aa82331aa5029e02280a7045a04fc6aa82331aa101a66c385910f263fb48178037014e19746c5404580d2011473c823b1cfd040e33086c10f6903fe15e8294808b01a402281fd1ced03ee1f9903281db0fd4076816c81d701d407580dd02e20dac0ab80ed02a903ae23780cda1c20be4407852f0262440c00789ec80eb0334068846f21c20be403a807920ee02dc0b8822701fe03ac15e806300b903ae29c852f0192086c03c806307d201740c88a251312289c49382a71431033603c80dd038d01be03781b6816702dc13190b4816307940a7802b03fa3ab2057c23b048e3aea054c2e10149029e6b78d6d046635ca04cc0990405014e02981e9040a09dc79d40a188b6360a043c06b010d026604c820504ee3d6a04dcdd90466374a04ccf5704663d42049c4c704c20b7c14b4091863e1d62043cf070c1101f63ae82c280f701ec03e8d891b2608cc6d0407d80fa07f411d8f9c80fb3eb41238f9480f701ec081811480f7026c03d8d1d00fa048c0c383cd0156119c023407d80f6347403e807b1f0901f603e807b0136021c4078fad04ea09b40568466810f203c257807d00f60e1409b91170d3a3a2c09e8ec080f701ec03ecd7d000203745b5809b008e203a03dc1fd00f60004043880f013601f2043c1fd04020dcc04d8463010e340c05240878d3a0da429780a680fb340c023c10d014a011c88185330a5e1ad421c407b83fa))) (q (q (ReplayFast.packedGroup 6 0x40bb83b90006048c008801b169a0224040808501de04d400a806300f240ac15080b7062a03d400f8de31b8e36b42bf805b045e0244161401f803e0f941618e251e3a39bc3ad808f033e016c01885e6803f006c71580231e45006e7a08dcd07ca3cda00ac16f053a0092001c00305620002001c001000601f43ca4003800205dc1dc8081026a03bc07880850112006400a8e1b1e5a373c00d80c90b1a1094093822b016a00440018133177500560bb8001010204d407780f1010a02240b7801f002a00960648425018204a407084b102a644e200ac01f000203c403180151e423c446e28ea10282393400e800320b2401c158401d8506047200ac01f000205dc1dc80ef01e202242ba801d002a00947998f3f0cb210f47a340258aea0a646d58e211c520a3421e80031dda38ba00ac0ef0002009414c8e211bfe0054718402580c63ccc79f843d023a0a1c7a3401d803a3a8c79f81411cb1007e0008177077203bc031808520560a7400f8575003a3ccc79f843f1cb1007e78c801f1e41007600e8001004a3dd40d385530e6a0b8a012c2991e32007e21f8e4c803b3884714843f1bed006e00c8f2d05323c4a00bc0050002022400b40198026006c00286eb02460acc04b8741000a0004044801920aa0f2200dc0050571006600283410001005e0398029027500562a980168027001400480008023003c00481c2801f0014000400d812e01e40108327003613240b586df1f8e43ac0bd80b9018605e2004cba3001a0b04002816f0026002430c82bd0c1616a400781cb0022005400c804915560c3425c4019802a0044004860b0c320af42d4807905fe00744d48ac1003243ac26e80e4803b0bfc30585a900f2072c00f84b913aa0c9c00e401f89722cb200ac0110c16002430c82bd0b5201e400781cb002a1a8c50d8079057a182c00481cb001e16a430c8011002a1a8c00c832913160076002912b099204da00cc1cb13e5005602484dd061a1a043e087c91f8e1aec6798aa305ee268a008c60b057a16a40318079001e072c00880150d46245c4a7816512e900564bb89830f9e2542008c049128a1f3c4ab4009857a18242ee860b0b52038c0318079001e00140b781cb0272031c317864d0c9614f4220829f08d21054780811d0426006c2648009123a24a4351892a80130c1c00482eb02d61b7c3e6801115d62c5452c88031521004600883530255004641889af0d46271a007c2bf001b182c0ac856102f90026006805d0011003624487e68013122426c8e87053237e2003c123000b001c3048057000a197400680dd000e0024043800f002a196c04a87bb08220be400880b0802b154c2a8811703fa3dea008c5710022005400bc5710b22413402f40159abe09dc6ae401183fa00ac7998e211e3242bc3bd400f80ae0034002865b01ba001c0048087012a1eec32e800f1e3a3e242bf860f0022104417c8e2501623cdc705812d01a900463048006801f015c00680050cb603740038009010e02543dd865d0c12020c78382f9009e02c40078f411e463ebc715822f0c1e035409681d2801f09e408b8d631ad234f4307857f045e075c381870521321de4067812d0c7100260068057000a0344007806f0cba07642218005001a015c068800f00de005401280f70012196c7b68f8b00a215f403080ef01e238946ec808f00620df43a285e7033a004200ac00500ae037403c80668023001c002800d01a2182c06e801903de0af411e400f800a015c05482c500c6032a004c057000a003406880090466077c10a85730cba07642a885910f261e447f68735002206ec3f481eb001e39aa008c057000a196c0e080d101ba017c4f18025002a3882004c0050cba003402b81d90aa2034432d80dd001209dc0e08f390ae216443c987911fda1cd40088f1f00be278c0128e27002b060c03340118fd207ac73b800f806e000a004c0d11ee607a42b885510b221e4c3c88fed0e6a003c00480ef1e2e278c70f400f807600fc6e98edb1dd50036002865b00ae001c00a800d00b20044354865d001e007411985711b16355c2a88069002d0076003800d000a003c02b80150cb601640e5865d056603742418da31b0e007407581151436018c33e86911245007602b801502120014162865b00ae016406e804b005e011408a806305d5003e02b8015001e005e00f8044801f015c09e802f003900360088057000a001c00a81cb0cba196c06e880f019a005c407800f03fa027401381e30019009e8b88c32801f1eec00780c9101e02ac354800d098205742628027167e2dc4049867b01ad003e5b98b4316962d043118b77043a00da006c0ab008e0ddc7a780fb001e00341a640178156015c06e804b11923d3c29780170711004602b8007002a004400fc04b0211005e8649136802b0734305401180ae0374008804518063004056880f002a011a008c0070c1600bc00b8011062e2d7200bcb5f027a30a2008c0571e9e00bc006800f20661a6c07d80050cb60374008806305d6005c1a680a4802f013400e813d0141004602b86a9000a197407f4007800a197402b80070ce20ed41a7812f04e202f416f801102d20c8c00acf4f001a003c2b1903f01f6011404e834d06ed0046003802f000a197405e812f076a196c02b80dd064601bc3dd8054800f01e402b80070022037400a80ad002d) (ReplayFast.packedGroup 3 0x3c002816301be001e087800d024a00b2002c68d000e070c005810f18d60cac36f8fc719c2001404b806301720004097811d01b20b0450c400b812e01e400980050dd60ae40104003858a005a000c00500320004044808501e203bc0bb83b90006002c6e88f5f1eae38741f28035032a0774774875b1fe21b2416590490ab1002e00080890102021407880ef026a05dc00a80030772018c09180110036007c00e80231eee3e947158f231d7600d40cf822f0282002c73f80f50235008e1f282c31c4a3c740ff8758803b00040318de31bb2379c6da8141058636cc3ad801d023a3fb46e182670072157c0d9401f81e2)) (q (ReplayFast.packedGroup 2 0x404b895b000603f4002800a800f000c07e800100c6025c4ad800b051600160b28972800700040318003124d00060008019000a002c04b8079021e09ac57384f70616122416485688003000400780db1c910016002828b001e037c1da82ff000d001600c800505fe002c3758b2b025a0c2a002c68d05fe) (ReplayFast.packedGroup 0 0x1e00240008063012e256c00389810006058c1c1400380c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29076 : (runProg 6 (evenMask 217) (s29076,get4 s29076 0) p29076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h56 h64 h72 h76 h80 h88 h91 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4176 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z5371 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1973 u104 104),(R Z6202 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),Z7082,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z174 72),Z4428,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1345,(R Z5547 u56 56),Z1345,Z1345⟩,⟨Z2241,Z6440,Z2241,Z2241⟩,⟨Z3183,(R Z7267 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z447 65),Z4708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z5777,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6610 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3498,(R Z7541 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z748 u16 16),(R Z5189 u56 56),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1797 103),Z6038,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2591 49),Z6846,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3756,Z7749,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4235,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),(R Z5410 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z6256,Z2041,Z2041⟩,⟨(R u124 Z2976 124),(R Z7129 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z267,Z4531,Z267,Z267⟩,⟨(R u91 Z1396 91),Z5599,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2299 45),(R Z6476 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3267 64),(R Z7324 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z510 u106 106),(R Z5079 u20 20),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1536 93),Z5816,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),(R Z6660 u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3569,(R Z7605 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5234,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,Z6076,Z1829,Z1829⟩,⟨(R u113 Z2714 113),(R Z6869 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3816,(R Z7785 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4294 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,(R Z5460 u56 56),Z1187,Z1187⟩,⟨(R u42 Z2152 42),Z6358,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7181,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z298,Z4566,Z298,Z298⟩,⟨(R u124 (R u91 Z1448 91) 124),Z5642,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u109 Z2324 109),Z6524,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z7383 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z569 12),Z5113,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1595 93),Z5964,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6753,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z926,(R Z5281 u56 56),Z926,Z926⟩,⟨(R Z1866 u104 104),Z6118,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2770,Z6952,Z2770,Z2770⟩,⟨Z3873,Z7846,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4354 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z5504 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z6408,Z2212,Z2212⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R Z7240 u104 104),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u103 Z342 103),Z4620,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1488 93),Z5723,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z6562,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3452,(R Z7508 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5148,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u42 Z1730 42),Z6002,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2553 113),Z6811,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3696,(R Z7707 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u91 Z971 91),(R Z5327 u20 20),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1931,Z6156,Z1931,Z1931⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7009 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4186,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1091,(R Z5377 u20 20),Z1091,Z1091⟩,⟨(R u103 Z2015 103),Z6208,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),Z7086,(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4456 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1350,Z5557,Z1350,Z1350⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6452 u88 88),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R Z3208 u128 128),Z7275,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z4720 u56 56),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u29 Z1508 29),Z5782,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3506,(R Z7546 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z776,(R (R Z5204 u20 20) u56 56),Z776,Z776⟩,⟨Z1815,Z6052,Z1815,Z1815⟩,⟨(R u113 Z2615 113),Z6851,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3761,(R Z7756 u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1147 u88 88),(R Z5417 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z6264 u104 104),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z2987 124),(R Z7145 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4539 u56 56),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u91 Z1408 91),Z5606,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2312 45),(R Z6488 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,(R Z7347 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z516 12),(R Z5086 u20 20),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1557 29),(R Z5858 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2499 49),(R Z6668 u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3594,(R Z7619 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5246,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z6084,Z1833,Z1833⟩,⟨Z2734,Z6887,Z2734,Z2734⟩,⟨Z3825,(R Z7799 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4308 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1196 u88 88),(R Z5469 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u42 Z2159 42),(R Z6369 u104 104),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u124 Z3033 124),(R Z7209 u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4574 u56 56),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1468 29),(R Z5648 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z6538 u104 104),Z2329,Z2329⟩,⟨Z3373,Z7492,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z579 12),Z5121,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u80 Z1644 80),Z5978,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2519 113),Z6757,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,(R (R Z7667 u88 88) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z931,Z5302,Z931,Z931⟩,⟨(R (R Z1870 u104 104) u116 116),Z6132,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2774,(R Z6973 u88 88),Z2774,Z2774⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4364,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1309,Z5512,Z1309,Z1309⟩,⟨Z2221,Z6416,Z2221,Z2221⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z7248,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4680 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1492 93),Z5741,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z6576,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3458,(R Z7516 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z693 u16 16),Z5156,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1759 u106 106),Z6010,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2557 113),(R (R Z6823 u88 88) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3712,(R Z7733 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z1017,(R (R Z5336 u20 20) u56 56),Z1017,Z1017⟩,⟨Z1941,Z6178,Z1941,Z1941⟩,⟨Z2818,Z7017,Z2818,Z2818⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4202,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R Z5385 u20 20),Z1111,Z1111⟩,⟨(R u103 Z2022 103),Z6216,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),Z7090,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4466,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,Z5576,Z1355,Z1355⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6460 u88 88),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z3228,Z7307,Z3228,Z3228⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z5058,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1528 93),(R Z5803 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u64 Z2443 64),(R Z6632 u116 116),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3536,(R (R Z7570 u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5211,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1821,Z6060,Z1821,Z1821⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z6857 u104 104) u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3793,(R Z7769 u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4252,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,Z5429,Z1155,Z1155⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6270 u116 116),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z3011,(R Z7150 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z284 72),Z4548,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1412 91),(R Z5613 u56 56),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2316 109),Z6500,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,Z7357,Z3325,Z3325⟩⟩,⟨⟨(R u91 Z550 91),Z5093,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5865 u56 56),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R Z7643 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R Z906 u20 20),(R Z5264 u56 56),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1837,Z6092,Z1837,Z1837⟩,⟨(R Z2756 u56 56),Z6907,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3850,(R (R Z7806 u104 104) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4316,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1203,Z5479,Z1203,Z1203⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨Z3042,(R Z7221 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4588,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1476 29),Z5711,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),(R Z6546 u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,Z7499,Z3385,Z3385⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5126,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5986,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6770,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3671,Z7688,Z3671,Z3671⟩⟩,⟨⟨Z936,(R Z5308 u56 56),Z936,Z936⟩,⟨(R u109 Z1906 109),(R Z6140 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R Z6986 u116 116),Z2778,Z2778⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4382,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z5520,Z1322,Z1322⟩,⟨Z2230,Z6424,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7252,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4691,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1496 93),Z5746,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6584,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3464,(R Z7525 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u80 Z708 80),Z5178,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1763 u106 106),Z6018,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2577 49),Z6832,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3719,Z7738,Z3719,Z3719⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5347 u20 20),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1949,(R Z6188 u88 88),Z1949,Z1949⟩,⟨Z2822,Z7029,Z2822,Z2822⟩,Z4155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4214,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1119,(R (R Z5404 u20 20) u56 56),Z1119,Z1119⟩,⟨(R (R u103 Z2026 103) u104 104),Z6242,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2946,(R (R Z7110 u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z255,Z4516,Z255,Z255⟩,⟨Z1359,(R Z5582 u56 56),Z1359,Z1359⟩,⟨(R u124 Z2276 124),(R Z6468 u88 88),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3259 u128 128),(R Z7312 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z506 u76 76),Z5072,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),Z5809,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2474 80),Z6640,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3550,(R Z7589 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5221,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1825,Z6068,Z1825,Z1825⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6863 u116 116),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3799,(R Z7774 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4270 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1170,(R Z5439 u56 56),Z1170,Z1170⟩,⟨(R Z2133 u106 106),Z6278,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3023 u27 27) u60 60),Z7174,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u72 Z288 72),Z4553,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u91 Z1440 91),Z5623,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2320 109),(R Z6512 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3333,(R Z7370 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u91 Z558 91),Z5100,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5954,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2511 113),Z6724,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,(R (R Z7652 u88 88) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z922,Z5272,Z922,Z922⟩,⟨Z1848,Z6113,Z1848,Z1848⟩,⟨Z2763,(R Z6947 u88 88),Z2763,Z2763⟩,⟨Z3857,Z7825,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5498,Z1254,Z1254⟩,⟨Z2206,Z6382,Z2206,Z2206⟩,⟨(R u124 Z3082 124),(R (R Z7230 u88 88) u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4604,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1484 93),Z5716,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6554,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3433,(R (R Z7504 u88 88) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5143,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5994,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6798 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3689,(R Z7697 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5317 u20 20),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1924,(R Z6148 u116 116),Z1924,Z1924⟩,⟨Z2783,(R Z6995 u116 116),Z2783,Z2783⟩,(R Z4128 u20 20)⟩⟩,⟨⟨⟨Z141,Z4404,Z141,Z141⟩,⟨Z1330,(R Z5538 u56 56),Z1330,Z1330⟩,⟨Z2237,Z6432,Z2237,Z2237⟩,⟨Z3158,(R Z7259 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z434 65),(R Z4696 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z5755,Z1500,Z1500⟩,⟨(R u45 Z2398 45),(R Z6602 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3489,Z7534,Z3489,Z3489⟩⟩,⟨⟨Z724,(R Z5183 u56 56),Z724,Z724⟩,⟨(R Z1788 u39 39),Z6030,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6841,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3737,(R Z7743 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R Z5364 u20 20),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1968,Z6194,Z1968,Z1968⟩,⟨(R u103 Z2830 103),Z7046,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4182,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),(R Z5372 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1974 u104 104),(R Z6204 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R Z7083 u88 88),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u72 Z179 72),Z4430,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1347,Z5549,Z1347,Z1347⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R Z3205 u128 128),(R Z7268 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z455,(R Z4715 u56 56),Z455,Z455⟩,⟨(R u29 Z1505 29),Z5778,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z6612 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3501,(R Z7542 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z755 80),Z5192,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1799,Z6040,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R Z6848 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3758,Z7750,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1144 u88 88),(R Z5411 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6258,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2979,Z7130,Z2979,Z2979⟩⟩,⟨⟨(R Z268 u8 8),Z4532,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u91 Z1400 91),Z5602,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2302 45),(R Z6482 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3268 64),(R (R Z7335 u88 88) u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5082 u20 20),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1553,(R Z5853 u56 56),Z1553,Z1553⟩,⟨(R u49 Z2496 49),(R Z6662 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3582,(R (R Z7606 u104 104) u116 116),Z3582,Z3582⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5236,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R Z6078 u116 116),Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R Z6871 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3818,Z7789,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4296 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,Z5462,Z1192,Z1192⟩,⟨(R u42 Z2156 42),Z6362,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z3030 124),(R Z7182 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z300,Z4568,Z300,Z300⟩,⟨(R u124 Z1452 124),(R Z5643 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),Z6534,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z573 12),Z5114,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6754,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R (R Z7662 u88 88) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z927,Z5283,Z927,Z927⟩,⟨(R (R Z1867 u104 104) u116 116),Z6120,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2771,(R Z6953 u116 116),Z2771,Z2771⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4355 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5505 u56 56),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2217,Z6410,Z2217,Z2217⟩,⟨(R (R u124 Z3101 124) u128 128),Z7241,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z343,Z4675,Z343,Z343⟩,⟨(R u93 Z1489 93),Z5724,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6564,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3454,(R Z7509 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5152,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,Z6004,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R Z6812 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3707,(R Z7712 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u91 Z979 91),(R Z5330 u20 20),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1936,Z6160,Z1936,Z1936⟩,⟨Z2815,(R (R Z7010 u104 104) u116 116),Z2815,Z2815⟩,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4187,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5378 u20 20) u56 56),Z1095,Z1095⟩,⟨(R u103 Z2016 103),(R Z6210 u116 116),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R Z7087 u104 104),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z191 u76 76),Z4462,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1352,Z5558,Z1352,Z1352⟩,⟨(R u12 Z2249 12),(R Z6454 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3209,(R Z7278 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u42 Z466 42),Z4729,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u29 Z1509 29),(R Z5784 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),(R Z6622 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3527,(R Z7553 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5206 u20 20),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1818,(R Z6054 u88 88),Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6853,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3763,(R Z7757 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4247,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,Z5420,Z1148,Z1148⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6266,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2990,(R (R Z7146 u104 104) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z275 72),(R Z4540 u56 56),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u91 Z1409 91),Z5607,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2313 109),Z6494,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z7353,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z517 12),(R Z5087 u20 20),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1567 29),(R Z5859 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2503 49),Z6674,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3595,Z7625,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5258,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z6086,Z1834,Z1834⟩,⟨Z2743,(R Z6893 u104 104),Z2743,Z2743⟩,⟨Z3830,(R Z7801 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4310 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1197 u88 88),Z5472,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u42 Z2160 42),(R Z6370 u104 104),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u124 (R u91 Z3034 91) 124),Z7217,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4575 u56 56),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1472 29),(R Z5649 u56 56),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z6540 u104 104),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3375,(R Z7493 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z580 12),Z5122,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5980,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R Z6758 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,(R Z7670 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z932,(R Z5303 u56 56),Z932,Z932⟩,⟨Z1871,Z6134,Z1871,Z1871⟩,⟨Z2775,(R (R Z6974 u88 88) u104 104),Z2775,Z2775⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4366,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1310,Z5516,Z1310,Z1310⟩,⟨Z2222,(R Z6418 u104 104),Z2222,Z2222⟩,⟨Z3105,(R Z7249 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z380 72),Z4686,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1493 93),Z5742,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2381 u106 106),(R Z6578 u116 116),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3460,Z7522,Z3460,Z3460⟩⟩,⟨⟨(R Z694 u16 16),(R Z5161 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1760 u106 106),Z6012,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2558 113),Z6829,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3715,Z7734,Z3715,Z3715⟩⟩,⟨⟨Z1018,(R Z5339 u20 20),Z1018,Z1018⟩,⟨Z1943,Z6182,Z1943,Z1943⟩,⟨(R u103 Z2819 103),(R Z7022 u116 116),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4210,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5386 u20 20) u56 56),Z1114,Z1114⟩,⟨(R u103 Z2023 103),Z6218,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2927 113),Z7092,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4467,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R Z5577 u56 56),Z1356,Z1356⟩,⟨(R u12 Z2260 12),(R (R Z6462 u88 88) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3229,(R Z7308 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u42 Z478 42),Z5062,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u93 Z1529 93),Z5805,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2452 64),Z6634,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3540,(R Z7580 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5213,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6858 u104 104),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3794,(R (R Z7770 u104 104) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4254 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1156,Z5430,Z1156,Z1156⟩,⟨(R u109 Z2121 109),(R Z6272 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3016,(R Z7152 u116 116),Z3016,Z3016⟩⟩,⟨⟨(R u72 Z285 72),Z4550,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1413,Z5615,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R Z6502 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3326,(R Z7362 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z554 91),Z5096,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1581 93),Z5868,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3616,(R (R Z7644 u88 88) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R Z907 u20 20),Z5266,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1838,Z6102,Z1838,Z1838⟩,⟨(R Z2757 u56 56),(R Z6911 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3853,(R Z7810 u104 104),Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4327,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5480,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2197,(R Z6377 u116 116),Z2197,Z2197⟩,⟨(R u91 Z3044 91),Z7224,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R u72 Z328 72),Z4599,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1477 29),Z5712,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z6548 u116 116),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3388,(R Z7501 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5138,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5988,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6771 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3672,(R Z7689 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5309 u56 56),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6142,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,Z6992,Z2780,Z2780⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4386,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,Z5532,Z1323,Z1323⟩,⟨Z2233,(R Z6426 u116 116),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7253,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4692,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1497 93),(R Z5748 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),Z6586,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R Z7531 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z709 80),(R Z5179 u56 56),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1765,Z6020,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6833 u116 116),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3724,Z7739,Z3724,Z3724⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5350 u20 20),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1956,Z6190,Z1956,Z1956⟩,⟨(R u103 Z2823 103),Z7039,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4215,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1120,(R Z5406 u20 20),Z1120,Z1120⟩,⟨(R (R u103 Z2027 103) u104 104),Z6244,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u42 Z2965 42),(R Z7120 u104 104),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z256,Z4519,Z256,Z256⟩,⟨(R u91 Z1388 91),(R Z5583 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u124 Z2285 124),(R (R Z6470 u88 88) u116 116),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3260 u128 128),(R Z7314 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5075 u20 20),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1533 93),Z5810,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6654 u116 116),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3555,Z7590,Z3555,Z3555⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5224,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1826,(R Z6070 u104 104),Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6864,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3800,(R Z7776 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4272 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1171,Z5441,Z1171,Z1171⟩,⟨(R u42 Z2144 42),Z6282,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3024 u27 27) u60 60),Z7178,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R u72 Z289 72),Z4555,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1441 91),Z5624,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2321 109),Z6514,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R (R Z7371 u104 104) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z560 u76 76),Z5101,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5956,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2512 113),(R Z6725 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R (R Z7654 u88 88) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z923,(R Z5273 u56 56),Z923,Z923⟩,⟨Z1853,Z6114,Z1853,Z1853⟩,⟨Z2764,Z6949,Z2764,Z2764⟩,⟨Z3861,(R Z7833 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4336,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1278 u27 27),(R Z5499 u56 56),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨(R u124 Z3088 124),(R Z7231 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4615,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1485 93),Z5719,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6556,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,(R Z7505 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5144 u56 56),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5996,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6799,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3690,(R Z7699 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u91 Z967 91),(R Z5318 u20 20),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨Z2785,Z6999,Z2785,Z2785⟩,Z4131⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4420,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1332,Z5540,Z1332,Z1332⟩,⟨Z2238,Z6434,Z2238,Z2238⟩,⟨(R u64 Z3169 64),Z7260,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4703,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1501 29),(R Z5757 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z6604 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,Z7536,Z3491,Z3491⟩⟩,⟨⟨(R Z745 u16 16),Z5185,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1789,Z6032,Z1789,Z1789⟩,⟨(R u49 Z2588 49),(R Z6842 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3738,(R Z7745 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5367 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1969,Z6196,Z1969,Z1969⟩,⟨(R u103 Z2832 103),(R Z7047 u116 116),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4183,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1083 93),(R Z5373 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,Z6206,Z1975,Z1975⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z7084,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z180 72),Z4446,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1348,Z5550,Z1348,Z1348⟩,⟨(R u42 Z2243 42),Z6444,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3206 u128 128),(R Z7270 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z459,(R Z4716 u56 56),Z459,Z459⟩,⟨(R u29 Z1506 29),(R Z5779 u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R Z6614 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3503,(R Z7543 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z756 80),(R Z5198 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u103 Z1808 103),Z6046,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6849,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3759,(R Z7754 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4239 u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1145 u88 88),(R (R Z5413 u20 20) u56 56),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6260,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u124 Z2983 124),(R Z7131 u116 116),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4535,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u91 Z1406 91),Z5603,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2303 45),(R Z6484 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3274 64),Z7344,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z512,(R Z5083 u20 20),Z512,Z512⟩,⟨(R u29 Z1555 29),Z5855,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),(R Z6664 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3589,(R Z7608 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5243 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z6080 u116 116),Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R Z6872 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3821,(R (R Z7797 u104 104) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4306 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z5463,Z1193,Z1193⟩,⟨(R u42 Z2157 42),Z6366,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u124 Z3031 124),Z7206,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z314,Z4571,Z314,Z314⟩,⟨(R u124 Z1454 124),Z5645,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2326 109),Z6536,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7489 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z574 12),Z5116,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u64 Z1624 64),Z5974,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),Z6755,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R (R Z7663 u88 88) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z929,Z5284,Z929,Z929⟩,⟨(R Z1868 u116 116),(R Z6122 u88 88),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2772,(R Z6963 u104 104),Z2772,Z2772⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4356 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5508,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2219,Z6412,Z2219,Z2219⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7242 u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4676,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1490 93),Z5738,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R Z6570 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,Z7513,Z3455,Z3455⟩⟩,⟨⟨Z671,(R Z5153 u56 56),Z671,Z671⟩,⟨Z1750,(R Z6006 u116 116),Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R Z6818 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3708,Z7714,Z3708,Z3708⟩⟩,⟨⟨(R u91 Z980 91),(R Z5331 u20 20),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1937,Z6170,Z1937,Z1937⟩,⟨(R u103 Z2816 103),(R Z7011 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4188,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R Z5380 u20 20),Z1107,Z1107⟩,⟨(R u103 Z2020 103),(R Z6212 u116 116),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2893,Z7088,Z2893,Z2893⟩⟩,⟨⟨Z194,Z4463,Z194,Z194⟩,⟨Z1353,(R Z5573 u56 56),Z1353,Z1353⟩,⟨(R u12 Z2251 12),(R Z6456 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3211,(R Z7279 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z471 12),Z4731,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1510 29),(R Z5785 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,(R Z6624 u104 104),Z2435,Z2435⟩,⟨Z3528,(R Z7555 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z806 80),(R Z5207 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1819,(R Z6056 u88 88),Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6854,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3764,Z7759,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1151,Z5422,Z1151,Z1151⟩,⟨(R (R Z2056 u8 8) u56 56),Z6267,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2997 u106 106),(R Z7148 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z276 72),Z4546,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u91 Z1410 91),Z5608,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2314 109),Z6496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R Z7354 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z519 12),Z5089,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1568 29),Z5862,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,(R (R Z7635 u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z883,Z5259,Z883,Z883⟩,⟨Z1835,Z6088,Z1835,Z1835⟩,⟨Z2754,(R Z6895 u116 116),Z2754,Z2754⟩,⟨Z3843,(R (R Z7803 u104 104) u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4312 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1198 u88 88),Z5476,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u42 Z2161 42),(R Z6371 u104 104),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R Z7219 u104 104),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4584,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1473 29),Z5652,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6542,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3382,Z7494,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z581 12),(R Z5123 u56 56),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5982 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6761,Z2522,Z2522⟩,⟨Z3651,(R (R Z7674 u88 88) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z933,Z5305,Z933,Z933⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6136,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2776,(R (R Z6976 u88 88) u116 116),Z2776,Z2776⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4367,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1316,(R Z5517 u56 56),Z1316,Z1316⟩,⟨Z2223,(R Z6420 u104 104),Z2223,Z2223⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7250,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4687,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1494 93),(R Z5743 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6580 u116 116),Z2382,Z2382⟩,⟨Z3462,(R Z7523 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z695 u16 16),Z5163,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1761,Z6014,Z1761,Z1761⟩,⟨Z2575,Z6830,Z2575,Z2575⟩,⟨Z3716,(R Z7735 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z1023,(R Z5342 u20 20),Z1023,Z1023⟩,⟨Z1945,Z6184,Z1945,Z1945⟩,⟨Z2820,(R Z7023 u116 116),Z2820,Z2820⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4211,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,(R Z5388 u20 20),Z1116,Z1116⟩,⟨(R (R u103 Z2024 103) u104 104),Z6224,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2933 113),Z7093,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z244,Z4514,Z244,Z244⟩,⟨Z1357,Z5579,Z1357,Z1357⟩,⟨Z2273,(R (R Z6464 u88 88) u104 104),Z2273,Z2273⟩,⟨Z3237,Z7310,Z3237,Z3237⟩⟩,⟨⟨Z491,(R Z5069 u56 56),Z491,Z491⟩,⟨(R u93 Z1530 93),Z5806,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2457 u16 16),Z6636,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,Z7581,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5218 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1823,Z6064,Z1823,Z1823⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6860 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3795,(R Z7771 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4256 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1158,Z5432,Z1158,Z1158⟩,⟨(R u109 Z2122 109),Z6274,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3021 u27 27) u60 60),(R Z7159 u116 116),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u72 Z286 72),Z4551,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u12 Z1425 12),Z5616,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2318 109),(R Z6504 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3327,(R Z7364 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z555 91),Z5097,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1583 93),(R Z5871 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,(R Z7645 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z920,Z5267,Z920,Z920⟩,⟨Z1840,Z6103,Z1840,Z1840⟩,⟨(R Z2760 u56 56),(R Z6926 u116 116),(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3854,(R Z7818 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4328,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5495 u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2198,(R Z6378 u116 116),Z2198,Z2198⟩,⟨(R u91 Z3045 91),(R Z7227 u88 88),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4602,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1479 29),(R Z5713 u56 56),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6550,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3390,(R Z7502 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5139,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5990,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6773 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3674,Z7690,Z3674,Z3674⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z5312,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6144,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2781,(R Z6993 u104 104),Z2781,Z2781⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4388,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,Z5533,Z1327,Z1327⟩,⟨Z2235,(R Z6428 u116 116),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7255,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z406,(R Z4694 u56 56),Z406,Z406⟩,⟨(R u93 Z1498 93),(R Z5749 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),Z6588,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3467,Z7532,Z3467,Z3467⟩⟩,⟨⟨(R u80 Z710 80),Z5181,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R Z1786 u39 39),Z6022,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3733,(R Z7741 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R Z1039 u116 116),(R Z5351 u20 20),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1957,Z6192,Z1957,Z1957⟩,⟨(R u103 Z2827 103),Z7042,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R Z5407 u20 20),Z1140,Z1140⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6246 u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2968 u60 60),(R Z7122 u116 116),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z265,Z4520,Z265,Z265⟩,⟨(R u91 Z1394 91),Z5586,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6472 u88 88) u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3261 u128 128),Z7316,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5077 u20 20),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1534 93),(R Z5812 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),(R Z6656 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,(R Z7591 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5225,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R Z6072 u104 104),Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z6865,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3811,(R Z7782 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4274 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1173,Z5442,Z1173,Z1173⟩,⟨(R u42 Z2150 42),Z6350,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z3026 124),Z7179,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z291,Z4556,Z291,Z291⟩,⟨(R u124 (R u91 Z1443 91) 124),(R Z5639 u56 56),(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2322 109),Z6516,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z7372 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z567 12),Z5104,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1593 93),Z5958,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z6742 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3635,(R Z7655 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z924,Z5275,Z924,Z924⟩,⟨Z1859,Z6115,Z1859,Z1859⟩,⟨Z2768,Z6950,Z2768,Z2768⟩,⟨Z3866,(R Z7835 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4351,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5501,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2210,(R Z6402 u88 88),Z2210,Z2210⟩,⟨(R u124 Z3094 124),(R (R Z7232 u88 88) u116 116),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4616,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1486 93),Z5720,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z6558,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3437,(R (R Z7506 u88 88) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5146,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,(R Z5998 u104 104),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6808,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3691,(R Z7705 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z969,(R Z5322 u20 20),Z969,Z969⟩,⟨Z1928,Z6152,Z1928,Z1928⟩,⟨Z2787,(R Z7001 u104 104),Z2787,Z2787⟩,Z4134⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4426,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1333,Z5541,Z1333,Z1333⟩,⟨Z2239,Z6436,Z2239,Z2239⟩,⟨(R u64 Z3171 64),(R Z7265 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4704,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),Z5774,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6606 u104 104) u116 116),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3495,(R Z7539 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z746 u16 16),Z5186,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1791 u39 39),Z6034,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6843,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3739,(R Z7746 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5368 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1971 u104 104),Z6198,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2833 103),Z7054,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4174 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4184,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1088 93),(R Z5376 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1976 u104 104),Z6207,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7085,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z183,Z4452,Z183,Z183⟩,⟨Z1349,(R Z5555 u56 56),Z1349,Z1349⟩,⟨(R u42 Z2244 42),(R Z6450 u88 88),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3207 u128 128),(R Z7272 u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4719 u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1507 29),Z5781,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3505,(R Z7544 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u80 Z757 80),(R Z5203 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u103 Z1809 103),Z6050,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),(R Z6850 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3760,(R Z7755 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,(R Z4240 u56 56),Z35,Z35⟩,⟨Z1146,(R (R Z5414 u20 20) u56 56),Z1146,Z1146⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6262 u104 104),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z2985 124),(R Z7137 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4536,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u91 Z1407 91),(R Z5604 u56 56),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2306 45),(R Z6486 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3280 64),(R Z7345 u104 104),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5084 u20 20) u56 56),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1556 29),Z5856,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2498 49),(R Z6666 u116 116),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3591,(R Z7612 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5245,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1832,Z6082,Z1832,Z1832⟩,⟨Z2731,Z6876,Z2731,Z2731⟩,⟨Z3823,(R Z7798 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4307 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u88 88),Z5464,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u42 Z2158 42),Z6368,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u124 (R u91 Z3032 91) 124),(R Z7207 u104 104),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z317,Z4572,Z317,Z317⟩,⟨(R u124 Z1457 124),Z5646,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2328 109),(R Z6537 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,Z7491,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z575 12),Z5117,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R Z1627 u16 16),Z5976,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),(R Z6756 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R (R Z7664 u88 88) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z930,Z5301,Z930,Z930⟩,⟨(R (R Z1869 u104 104) u116 116),Z6130,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2773,(R Z6965 u116 116),Z2773,Z2773⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4362,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨Z2220,Z6414,Z2220,Z2220⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z7245,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4679 u56 56),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1491 93),(R Z5739 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z6572 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3456,(R Z7514 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z688,Z5155,Z688,Z688⟩,⟨Z1751,(R Z6008 u116 116),Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z6822 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3710,Z7725,Z3710,Z3710⟩⟩,⟨⟨Z985,(R Z5335 u20 20),Z985,Z985⟩,⟨Z1940,Z6171,Z1940,Z1940⟩,⟨Z2817,(R Z7016 u116 116),Z2817,Z2817⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4195,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R Z5381 u20 20),Z1108,Z1108⟩,⟨(R u103 Z2021 103),Z6214,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2895 49),(R Z7089 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4464,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,Z5575,Z1354,Z1354⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6458 u88 88),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u64 Z3216 64),Z7285,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4732,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u93 Z1527 93),Z5788,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u64 Z2441 64),(R Z6630 u116 116),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3531,Z7559,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z807 80),Z5209,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1820,Z6058,Z1820,Z1820⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6856 u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3767,Z7761,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4251,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,(R Z5427 u56 56),Z1154,Z1154⟩,⟨Z2083,Z6268,Z2083,Z2083⟩,⟨Z2999,(R Z7149 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z277 72),Z4547,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u91 Z1411 91),Z5612,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2315 109),Z6498,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3321,(R Z7356 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z538 u27 27),Z5091,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u29 Z1569 29),(R Z5864 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z6678,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,(R Z7636 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R Z904 u20 20),Z5262,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1836,Z6090,Z1836,Z1836⟩,⟨(R Z2755 u56 56),Z6901,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3848,(R (R Z7805 u104 104) u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z88,Z4314,Z88,Z88⟩,⟨(R Z1199 u88 88),(R Z5477 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u42 Z2162 42),(R Z6372 u104 104),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u91 Z3041 91),Z7220,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4587,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1474 29),Z5708,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6544,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3384,(R Z7495 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z585 12),Z5125,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5984 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6769,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3656,(R Z7680 u88 88),Z3656,Z3656⟩⟩,⟨⟨Z934,Z5306,Z934,Z934⟩,⟨(R u109 Z1905 109),(R Z6138 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R Z6984 u104 104),Z2777,Z2777⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4368,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,Z5519,Z1321,Z1321⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7251 u116 116),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4688,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1495 93),Z5745,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z6582,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z7524,Z3463,Z3463⟩⟩,⟨⟨Z696,Z5164,Z696,Z696⟩,⟨(R Z1762 u106 106),Z6016,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6831 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3718,Z7736,Z3718,Z3718⟩⟩,⟨⟨Z1029,(R Z5343 u20 20),Z1029,Z1029⟩,⟨Z1946,(R Z6186 u88 88),Z1946,Z1946⟩,⟨(R u103 Z2821 103),(R Z7025 u116 116),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4212,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1117,(R Z5389 u20 20),Z1117,Z1117⟩,⟨(R (R u103 Z2025 103) u104 104),Z6238,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2942,(R Z7099 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z247,Z4515,Z247,Z247⟩,⟨Z1358,Z5580,Z1358,Z1358⟩,⟨(R u124 Z2274 124),(R Z6466 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3258 u128 128),Z7311,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z502,Z5071,Z502,Z502⟩,⟨(R u93 Z1531 93),(R Z5807 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2468 80),Z6638,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3547,Z7588,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5220,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1824,Z6066,Z1824,Z1824⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6861 u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3797,(R Z7773 u104 104),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4258 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z5434,Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z6276,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3022 u27 27) u60 60),Z7165,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨(R u72 Z287 72),Z4552,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R (R Z1435 u20 20) u27 27) u60 60),(R Z5621 u56 56),(R (R (R Z1435 u20 20) u27 27) u60 60),(R (R (R Z1435 u20 20) u27 27) u60 60)⟩,⟨(R u109 Z2319 109),(R Z6510 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3328,Z7365,Z3328,Z3328⟩⟩,⟨⟨(R u91 Z557 91),(R Z5098 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5922 u104 104),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,(R (R Z7646 u88 88) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z921,Z5268,Z921,Z921⟩,⟨Z1846,Z6106,Z1846,Z1846⟩,⟨Z2762,Z6946,Z2762,Z2762⟩,⟨Z3855,(R Z7821 u116 116),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4332,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5497,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2199,(R Z6379 u116 116),Z2199,Z2199⟩,⟨(R u124 Z3081 124),(R Z7228 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4603,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1483 29),Z5715,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6552,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3425,(R Z7503 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5142,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5992,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),Z6797,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,(R Z7691 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z959 u20 20),(R Z5313 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1917 109),(R Z6146 u116 116),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2782,Z6994,Z2782,Z2782⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4403,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,Z5537,Z1328,Z1328⟩,⟨Z2236,Z6430,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7257 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4695 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z5752,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),Z6592,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R Z7533 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z722,Z5182,Z722,Z722⟩,⟨(R Z1787 u39 39),Z6024,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6840 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3735,(R (R Z7742 u104 104) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z5363 u20 20),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1967,Z6193,Z1967,Z1967⟩,⟨(R u103 Z2829 103),(R Z7045 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4231,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),(R (R Z5408 u20 20) u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2029 103),Z6254,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2973 124),Z7128,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z266,Z4530,Z266,Z266⟩,⟨(R u91 Z1395 91),Z5598,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2298 45),(R Z6474 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3263,Z7317,Z3263,Z3263⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5078 u20 20),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1535 93),(R Z5813 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),(R Z6658 u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3566,(R Z7597 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5233,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z6074,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z6867,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3813,(R Z7784 u116 116),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4280 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1174,Z5458,Z1174,Z1174⟩,⟨(R u42 Z2151 42),(R Z6354 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3028 124),(R Z7180 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z292,Z4565,Z292,Z292⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5641,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2323 109),Z6520,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R Z7377 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z568 12),(R Z5111 u56 56),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1594 93),Z5962,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z6752 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R (R Z7660 u88 88) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z925,Z5276,Z925,Z925⟩,⟨(R (R Z1865 u104 104) u116 116),Z6116,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2769,(R Z6951 u104 104),Z2769,Z2769⟩,⟨Z3868,Z7844,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4352,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z5502,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2211,(R Z6404 u88 88),Z2211,Z2211⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z7239,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨Z340,Z4619,Z340,Z340⟩,⟨(R u93 Z1487 93),(R Z5721 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3451,(R Z7507 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5147,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u42 Z1723 42),(R Z6000 u104 104),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2532 49),(R Z6810 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3694,(R (R Z7706 u104 104) u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z5323 u20 20) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1930,Z6154,Z1930,Z1930⟩,⟨(R (R Z2808 u39 39) u56 56),Z7004,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩,Z4136⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4427,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1341,Z5546,Z1341,Z1341⟩,⟨Z2240,Z6438,Z2240,Z2240⟩,⟨Z3176,(R (R Z7266 u104 104) u116 116),Z3176,Z3176⟩⟩,⟨⟨(R u65 Z446 65),Z4707,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1503 29),(R Z5775 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),(R (R Z6608 u104 104) u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3496,(R (R Z7540 u104 104) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R Z747 u16 16),(R Z5188 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1796 103),Z6036,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2590 49),Z6845,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3741,(R Z7748 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5369 u20 20) u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1972 u104 104),Z6200,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2835,(R Z7060 u104 104),Z2835,Z2835⟩,(R Z4175 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29076 ok29076)
